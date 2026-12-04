import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c777M : Machine 4 := unpackMachine4 1035181377
noncomputable def c777tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f0bb259aa82c2ec966aa210bb259aa8bde0c966aa0b783259aa885e0c966aa005bb259aa88420c966aa00583259aa82c20c966aa000000d96140000000060000030c9180000ac966aa2f083259aa8
noncomputable def c777tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x160f7bef04b083defbc100012cd5e5400055ef79500019abde54002bdefbc100019abca040003def281000157bca04000000328185eec966aa2f7bb259aa80000648ca040003def795
noncomputable def c777tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789118818984) c777tllll c777tlllr
noncomputable def c777tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x210855efbc1016157bef04b0855efbc1bdeef7bef04b7bbdefbc185eef7bef04002d5efbc1842ef7bef0405bbdefbc12c2ef7bef061783defbc1bc20f7bef04b783defbc1bde0f7bef06f0bbdefbc1
noncomputable def c777tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c219abef0610866afbc1000b9abef0617bd5efbc1bdef57bef0405866afbc1bc2f57bef04b0bd5efbc1842f57bef06f7855efbc12de157bef0617855efbc1016f57bef04b7bd5efbc1
noncomputable def c777tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232053001153) c777tllrl c777tllrr
noncomputable def c777tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269955161025) c777tlll c777tllr
noncomputable def c777tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f084b35bc12c212cd6f061084b35bc1000b2cd6f0617be6afbc1bdef9abef040584b35bc1bc2f9abef04b0be6afbc1842f9abef06f7866afbc12de19abef0617866afbc1016f9abef04b7be6afbc1
noncomputable def c777tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8420f7bdf76f083def7dd0160f7bdf76f7bcb35bc1000af7bdf74b083def7dd2def2cd6f0610bcb35bc1bc2f2cd6f0405bcb35bc185e12cd6f06f784b35bc12c2f2cd6f0617bcb35bc1
noncomputable def c777tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788205362113) c777tlrll c777tlrlr
noncomputable def c777tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x842157bdf76f0855ef7dd016157bdf76f7bbdef7dd000b57bdf74b0855ef7dd2deef7bdf7610bbdef7ddbc2ef7bdf7405bbdef7dd85e0f7bdf76f783def7dd2c2ef7bdf7617bbdef7dd
noncomputable def c777tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84219abdf76f0866af7dd01619abdf76f7bd5ef7dd000b9abdf74b0866af7dd2def57bdf7610bd5ef7ddbc2f57bdf7405bd5ef7dd85e157bdf76f7855ef7dd2c2f57bdf7617bd5ef7dd
noncomputable def c777tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788216608733) c777tlrrl c777tlrrr
noncomputable def c777tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788191442909) c777tlrl c777tlrr
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232070564801) c777tll c777tlr
noncomputable def c777trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb784b357dd84212cd5f76f084b357dd01612cd5f76f7be6af7dd000b2cd5f74b084b357dd2def9abdf7610be6af7ddbc2f9abdf7405be6af7dd85e19abdf76f7866af7dd2c2f9abdf7617be6af7dd
noncomputable def c777trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab46cb24680556586d26000a0001438055000030200006cb0c08002b0c950e85ef2cd5f76f0bcb357dd2def2cd5f74b0bcb357ddbde12cd5f7405bcb357dd842f2cd5f76f7bcb357dd
noncomputable def c777trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300033849309) c777trlll c777trllr
noncomputable def c777trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85eef7be0faf7bbdef83ebc2ef7be0f8b0bbdef83e842ef7be0f8b7bbdef83ebde0f7be0f8b783def83e85e0f7be0fa1083def83e0160f7be0f8b083def83ebc20f7be0f805bbdef83e
noncomputable def c777trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85ef57be0faf7bd5ef83ebc2f57be0f8b0bd5ef83e842f57be0f8b7bd5ef83ebde157be0f8b7855ef83e85e157be0fa10855ef83e016157be0f8b0855ef83ebc2157be0f805bd5ef83e
noncomputable def c777trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761198654) c777trlrl c777trlrr
noncomputable def c777trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736032830) c777trll c777trlr
noncomputable def c777trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cb3583e85ef9abe0faf7be6af83ebc2f9abe0f8b0be6af83e842f9abe0f8b7be6af83ebde19abe0f8b7866af83e85e19abe0fa10866af83e01619abe0f8b0866af83ebc219abe0f805be6af83e
noncomputable def c777trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdef2cd60fa0ad1b2c94a2def2cd60fa10bcb3583ebc2f2cd60fa17bcb3583e016f2cd60fa1784b3583ebde12cd60faf084b3583e2c212cd60fa1084b3583e2de12cd60f8b0bcb3583e
noncomputable def c777trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23701182526) c777trrll c777trrlr
noncomputable def c777trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85eec96555af7bb259556bc2ec965558b0bb259556842ec965558b7bb259556bde0c965558b78325955685e0c96555a10832595560160c965558b083259556bc20c96555805bb259556
noncomputable def c777trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85d5964b3aef756592cebbc15964b3acb056592ceb8415964b3acb756592ceb000a001b2aef756592d660001961920cb756592d668415964b59af056592d6685d5964b5980556592ceb
noncomputable def c777trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757362928998) c777trrrl c777trrrr
noncomputable def c777trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207563757898) c777trrl c777trrr
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778762302) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788234172381) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x64b2036659ae592cd5f57bdef79b2c619396180030000), (unpackWindows 23 3 5 0x17bde17b96f7bc2f085cb0b80b7bde10bc0b785e10842058400585eea85d45baaf05420a2c1402a80028000), c777t⟩
theorem c777tllll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tllll.values = true := by
  decide +kernel
theorem c777tlllr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlllr.values = true := by
  decide +kernel
theorem c777tlll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789118818984) c777tllll c777tlllr (by decide +kernel) c777tllll_closed c777tlllr_closed
theorem c777tllrl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tllrl.values = true := by
  decide +kernel
theorem c777tllrr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tllrr.values = true := by
  decide +kernel
theorem c777tllr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232053001153) c777tllrl c777tllrr (by decide +kernel) c777tllrl_closed c777tllrr_closed
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269955161025) c777tlll c777tllr (by decide +kernel) c777tlll_closed c777tllr_closed
theorem c777tlrll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlrll.values = true := by
  decide +kernel
theorem c777tlrlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlrlr.values = true := by
  decide +kernel
theorem c777tlrl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788205362113) c777tlrll c777tlrlr (by decide +kernel) c777tlrll_closed c777tlrlr_closed
theorem c777tlrrl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlrrl.values = true := by
  decide +kernel
theorem c777tlrrr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlrrr.values = true := by
  decide +kernel
theorem c777tlrr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788216608733) c777tlrrl c777tlrrr (by decide +kernel) c777tlrrl_closed c777tlrrr_closed
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788191442909) c777tlrl c777tlrr (by decide +kernel) c777tlrl_closed c777tlrr_closed
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232070564801) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trlll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trlll.values = true := by
  decide +kernel
theorem c777trllr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trllr.values = true := by
  decide +kernel
theorem c777trll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300033849309) c777trlll c777trllr (by decide +kernel) c777trlll_closed c777trllr_closed
theorem c777trlrl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trlrl.values = true := by
  decide +kernel
theorem c777trlrr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trlrr.values = true := by
  decide +kernel
theorem c777trlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761198654) c777trlrl c777trlrr (by decide +kernel) c777trlrl_closed c777trlrr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736032830) c777trll c777trlr (by decide +kernel) c777trll_closed c777trlr_closed
theorem c777trrll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trrll.values = true := by
  decide +kernel
theorem c777trrlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trrlr.values = true := by
  decide +kernel
theorem c777trrl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23701182526) c777trrll c777trrlr (by decide +kernel) c777trrll_closed c777trrlr_closed
theorem c777trrrl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trrrl.values = true := by
  decide +kernel
theorem c777trrrr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trrrr.values = true := by
  decide +kernel
theorem c777trrr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757362928998) c777trrrl c777trrrr (by decide +kernel) c777trrrl_closed c777trrrr_closed
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207563757898) c777trrl c777trrr (by decide +kernel) c777trrl_closed c777trrr_closed
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778762302) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788234172381) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 1035189377
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd0033000f100fc40cf0000c000f00c3c03cf0
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c230c0b0f0233c0803023000b0c023300b0302
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e330383c0e30c38c00ec0f080fc2c3f08300e
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf330f0ccc33303ccc0c330f338c0330c0cccc33
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 1035197377
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4b357950000f48ca040003f357950000000ca055a83259aa856aec966aa0000192328156af57e6aa0002d5f9aa856a157e6aa000055e91800000000060000030c918000000365850002b259aa8
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6cb0c08002800050ebab52cd5f74aad4b357dd82b52cd5f74055000030282b4fcd5f76ead4b35bc12ab4fcd5f74aad4b35bc182b4fcd6f06ead3f35bc182b52cd6f06ead3f357dd
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733700381633) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56a157e55595abd5f955682b46cb252a0ad4b3583ebab52cd60faead1b2c94abab4fcd60f8aad3f3583e82b4fcd60f80556586d26000b57a5438aad1b2c91a01559abf498aad4b3583e
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd415964b3af5756592cebd5d59abf3ac05566afcebd4159abf3ac0556592ceb00019abd20f5756592d660001961920f57566afd6656aec96555b50566afd66d415964b5980028006cab
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488258962774) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722244878) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3259abf2036659abf35cb259abcd9655e9619396180030000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733700381633) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488258962774) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722244878) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 1035053397
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300023000800f100fc403cd0f3c000cc000c030f0033c00ccc
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cccc0330c0cc033330c3830cec3308c00e0c0383cce
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 1035061397
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xe85f485522a201c8506c000000003140400004090c5010004a141954a0000584e85f300000000000c000000850243000000001a14050001784e85f30
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x585024c0e01229c84e8a14014c000006020001400003038001284e84a7d48a8807216ce400004195574900000e85f4974048a1a13a285
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319554163596089) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89b90000071c8001785064c56017306850919805cc721424665cc9001a13908532401c84e420053068509098014c7214242614c9001a13909732401c84e42
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa89b0007219301730684e864c014c7213a19301731c84e864c048a7214198b2a26c001c921800001a14090300014000684cc014c1a13a193
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 185383673504902) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 605710647827482) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x1c8613a100684001c85065c8501a141c84e1a13a1409000180000), (unpackWindows 9 3 6 0x122a22a26c00170004805cc00530048a000140000), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319554163596089) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 185383673504902) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 605710647827482) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 1035069397
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc20030b00c2c000803cd00008c002003c43cf00033030f0000c000f0033c003f1
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc333300cc3cce000cc30330c338c30e00338300e00038c00e00c380cce
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 1035093397
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400cc033300cf0000c00f300c3c03cf0
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33308c0c2c3308c00200fc403cdc000b00c2
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c783tll c783tlr
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc333333ccc0333300cc303330ccc30ce33c383f0e30c38c3c230038300e0cc383cce
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1035109397
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0033000f100fc40cf0000c000f00c3c03cf0
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c080f02c3c0b03023000b0c0233008c302
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f038c30e33c38300ec330b03c230038cc0e
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc033330ccccc33300cc3033030cc3c33
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 1035117397
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030b0cc200f3700023000800cc003c40cf0000c030f00f3c003f1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf330c0cc033330ccc30ce0f338c30e30038300e33c38c033
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 1035149397
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100ff700020f3c000cc000c030f0033c000f1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cccc0330c0cc033330c3830cec3308c00e0c0383cce
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 1035173397
noncomputable def c787tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaacc6f1ba892b31bc6ea0aa946f1ba892a51bc6ea32a946f1ba80001bbc460000000db714000000006000006dc918000011bc4600002c6f1ba8
noncomputable def c787tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x92a5ba6eea32aceef1ba8000bb66eea0aa96e9bba8caa5bbc6ea0aaceef1ba8000bbbc6ea0aa96ef1ba892a5bbc6ea24aceef1ba8
noncomputable def c787tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482353343400) c787tlll c787tllr
noncomputable def c787tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15255e37cc9565578df3240005e378950000cdde2540555e37cc90000000ca0400039232812ab3ba6eea24acee9bba8cab3ba6eea00005e23281
noncomputable def c787tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000143952553778e556554dde3940550000302549578de3955955e378e554954ddf3255955377cc9015578de39405553778e5
noncomputable def c787tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22904536265) c787tlrl c787tlrr
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481455410088) c787tll c787tlr
noncomputable def c787trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x152533779465654cdde5195255e37946565578de518055337794692b8036e8c8aae00db63a000b1bc5438002eef150e01546dbb8980555e37946
noncomputable def c787trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcab31bc557b2a946f155e2ab31bc557a4acc6f155ecab8036e948aa946f155e54954dde519595537794692b8036e94a4a946f155e
noncomputable def c787trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22904535366) c787trll c787trlr
noncomputable def c787trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24a96e9b55ecaa5ba6d57a4a96d9b55ecaa5b66d578aa96e9b55e92b3bbc557b2aceef155e92a5bbc557b2a96ef155e2ab3bbc5578aa96d9b55e
noncomputable def c787trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56546dd37cc0028006dab01546db37cd5251b74df354946dd39b95951b74e6e92b3ba6d57b2acee9b55e54946db39b80001b6e483
noncomputable def c787trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733615863134) c787trrl c787trrr
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732676691294) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786208014) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x374ded9b01b74ddd9bbde3736e9bbc63789b6e36d9b7240030000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c787t⟩
theorem c787tlll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlll.values = true := by
  decide +kernel
theorem c787tllr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tllr.values = true := by
  decide +kernel
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482353343400) c787tlll c787tllr (by decide +kernel) c787tlll_closed c787tllr_closed
theorem c787tlrl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlrl.values = true := by
  decide +kernel
theorem c787tlrr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlrr.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22904536265) c787tlrl c787tlrr (by decide +kernel) c787tlrl_closed c787tlrr_closed
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481455410088) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trll.values = true := by
  decide +kernel
theorem c787trlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trlr.values = true := by
  decide +kernel
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22904535366) c787trll c787trlr (by decide +kernel) c787trll_closed c787trlr_closed
theorem c787trrl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trrl.values = true := by
  decide +kernel
theorem c787trrr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trrr.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733615863134) c787trrl c787trrr (by decide +kernel) c787trrl_closed c787trrr_closed
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732676691294) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786208014) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c789M : Machine 4 := unpackMachine4 1035189397
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc2c0f08c00200ff70002c030800cc003c40cf0000c030f00f3c003f1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333ccc0333300cc303330ccccf0e0c338300ec3f08c00e30c383cce
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 1035197397
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab91ddf324000337789500011dde25400039232815733ba6eea000000032810001148ca055ccde3bba8000b78eeea15c95e3bba80000036dc5000000001800001b7246000005e29180000bb66eea15c96e9bba8
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x551b6ee26000bb725438002de2950e01540000c0a4ae53778e5cab94dde394002800050ecab91dde394aae47778e592b91dde3964ae5377cc9cab91ddf324aae5377cc9cab94ddf324aae53778e5
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520683871433) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x573378ed5795c96d9b55e572578ed57a4ae00dba5292b94dde51b2ae5377946cab8036e94b2ae47779462ab91dde51a4ae477794692b8cdde51a4ae00dba322ab8036d8e8aae3377946cab8cdde518aae5377946
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x39951b74df3e655bbc77cf9251b74df30155bbc77cc0028006dab01546db37cf9256ef1df300006db920f9251b74e6ee6546dd39bb9256ef1e6e5733ba6d57b9251b6ce6ee655bbc79b80006ef1483
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497180517726) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22933347878) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ba6ef1ded9b01b74dde3bbb37736e9bbc4db71b6cbc53b7240030000), (unpackWindows 10 3 5 0x32ae495c2ab8ae655c9732ae49402a80028000), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520683871433) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497180517726) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22933347878) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 1035109437
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000fc033c03cf00c0f0ff30003c0fc30000c0f0303ccc030f0
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30203c0b0c023300b030200f37000200fc430cd0f334c002
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c791tll c791tlr
noncomputable def c791trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e00c38c00e0c038cc0e0330b0cc233c0800c2c030b03c2
noncomputable def c791trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33333ccccc330f0cc0333300cc303333c3830ce0f3380c33
noncomputable def c791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c791trl c791trr
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791trl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791trl.values = true := by
  decide +kernel
theorem c791trr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791trr.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c791trl c791trr (by decide +kernel) c791trl_closed c791trr_closed
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 1035189437
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f03cf00c0f030f0000c0f030003c00cf0
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f08c00200f08000200fc430fd00ff70002
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c792tll c792tlr
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccc303303ccc00330f33803ce300cc30ce33c3800ce0c03b0fc200038c00e03c380cce
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 1035053457
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33c008c0df034c0e33c7cfc03c40fc00c303033f3cf1
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 1035109457
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc020300b0c02c000803cd00008c0020c03400f100fc430f0000c000f0003f03c0d
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cc3c330c0cc0033300cc0c330f038300e33038000ec3c08cf023003830ce
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 1035157457
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfc3dc008c0ef3f00f100c00fc33f0c3d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 1035189457
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000b03c200008303d00ff70002003c43cf0003f030f0000c000f0033c003f1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333cccc0330f33800330c0cccf0e00338c00ec3f08000e0c03830ce
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 1035045477
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c3303c403003f3002
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 2315045497
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0ff03b0023038c3333c7cfc03c40fc00c303033f3cf1
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 3595045497
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0f30ccc02303800fc3c703103c70fc00c00fc00c7002
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 4875045497
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f3038c3303c403003f3002
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8715045497
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cc0f100c003c03f3002
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 16395045497
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc33f008c0ef0cfc3103c4cfc00c00fcf3f3002
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 17675045497
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e30cf00200c00fc03c7c02
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 18955045497
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc0e30cfc33f3f00f100c00fc33f3002
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 21515045497
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f3038c3303c403003f3002
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 1035109537
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1540b772c0000000328101770b772a0002e6ddca801779b772a000000dd79401760b772a00001baf1800000000060000040c918000019a74600002c2ddca8
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb9a754380007730916000a0001438002c0c950e000a6ebd438002dbb986d01540000c080005bb98150001d78ca0400053a3281000b6ee76a40007730302
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26358401) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1779b75598aa60006f76dabd6ee6d6805d82dd56601770b75598aaf5bb9b52dabc0002d6805500dd63e2abddcc2c680556606f2600256ee690b6af7730b5a
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x155dcdbbecbb57736efb2a98005bbec0556616efb2ed5985bbec0028006eab0001dcd3b2cbb57736f762ed4005bdd8bb56616f760001981920cbb50016efb
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22942011254) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429955676954) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xcdbb0b7416ee69d01bb6ee7b9b6616002ddcd3b981baf819398180030000), (unpackWindows 6 3 5 0x5d954c2ed402a80028000), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26358401) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22942011254) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429955676954) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 1035189537
noncomputable def c807tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c243140400000000c5010000062431404049b4567d92801251159f64a0015b4567d92800528059f64c0049b0167d92801250059f64a0015b0167d9280000067cf0c000000000003000000111890c00000045c2430000000019f3c5000054567d928
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a6511a02628c800000586852a07d94561a0001467cf2838000544624a0e000151709283800007d94521600001f6511808001259f6516d0052800001808001259f65b510000167d94454000559f65b290001567d945b4000500000a0e
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2096153857) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x49428001681f852a07d94567214a30000681f8015b4567ca660126c059f299804944567ca660126d159f299804940167ca6650a81f6515969b2a07d94565a50a8000005968014a0067cc3e0004967d9511800007d945c4a6ca8000005968015b0167ca66
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x126ca65159f834942994567e0c56ca65159f8314a3000167e0c56ca00059f8349b2800167e0c014a65159f830001400067cac00006511890300001945c240c56ca6515a07e49b28001681f9250a6515a07e49b29945681f9250a00059f83
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95425583751294) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1419035222054) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x4567c059f0067d945c59f65945600059f65119f3d1709446259446000180000), (unpackWindows 11 3 6 0x49b0056c049400048528c49b2856ca49428014a000140000), c807t⟩
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tll.values = true := by
  decide +kernel
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2096153857) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95425583751294) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1419035222054) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 1035109557
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330080f02c0008c002c300800f100fc430f0000c000f0003f003cd
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc330f0ccc0330c0cc0c33330383c0e33c08c00e0c03830ce
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 1035117557
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100f3700020f3c000fc000c030f0033c000f1
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33300cc303303ccc30ce30038300e33c383cce
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 1035189557
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002c0f0803f100ff700020f3c000fc000c030f0033c000f1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec3f08c00e0c0383cce
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1035197557
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11dde25400053778950001148ca04002829bbb00000000ca040001b6f28157240a6eea15c95e3bba8573378eeea000000db794000000006000005e29180000b78eeea15cc829bba8
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x550000302000a000143a4ae53778e5cab91dde394aae53778e5cab94dde3972ae5377cc92ab91dde394aae5377cc992b91ddf3272ae4777cc992b94ddf3264ae47778e5
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733977476297) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x573378ed5795c9029b55ecab8000294b2ae537794692b800029495c95e3b55e2ab94dde51a4ae4777946cab91dde51800280db63e2b3800028680556ef1e262ab91dde51a4ae5377946
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39950014df3015800537cf9956ef1df30155bbc77cf9256ef1df3e49400537cf9950014e6e0001bbc520f9956ef1e6e0158001b9bb9256ef1e6ee49400539b80028006dab
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498006795614) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769824014) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x14dde3b01b74dde3bb8014dde378a40030000), (unpackWindows 11 3 5 0x195724ae155c5732ae48056732ae49402a80028000), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733977476297) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498006795614) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769824014) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 1035053577
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300023000800f100fc403cd0f3c000fc000c030f0033c00cfc
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec0f08c00e0c0383cce
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 1035069577
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0b03c2c000803cd00008c002003c43cf0003f030f0000c000f0033c003f1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333cccc0330f33800330c0cc00ce0c3380f0e30038300e33c380cce
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1035093577
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300023000803f1003c40cf100f343cf0003f030f0000c00f30033c00cfc
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf330fccc30330f338c03303ccccf0e0fc38c00ec0f08c3c20c03830ce
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1035109577
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c080f02c3c0b0c02c0008c0023300803f1003f000f1033c00030003c030f00f3c003cd
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf330f0cc0f33030ccc0330c0cccc330c3383c0e33c38300ec0f08c00e330383cce
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1035117577
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100f3700020f3c000fc000c030f0033c000f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec0f08c00e0c0383cce
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 1035133577
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c2c0008c00200ff400f100fc400020c3f03cf0003f030f0000c000f0033c03cfc
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf330c0cc0f33000cc3cce00f38c0330c338cf0e00338300e00038c00e03c380cce
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1035149577
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100ff700020f3c000fc000c030f0033c000f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec0f08c00e0c0383cce
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 1035173577
noncomputable def c819tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aaefabeaa0aa83eafaa882a0fabeaa2ea83eafaa800019abc60000000d96940000000060000034c91800000fabc600002beafaa8
noncomputable def c819tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa0d966aa20abe6afaa8baaf9abeaa0002b659aa882a19abeaa2ea866afaa8baaefabeaa0002e6afaa82aa19abeaa0aabe6afaa8
noncomputable def c819tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125667496) c819tlll c819tllr
noncomputable def c819tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15557d6f0400055e3281000157d5e540004b35795baaed966aa00000003281baa0d966aa0aabb659aa882aed966aa00001923281
noncomputable def c819tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15054b357dd541557d5f7557555f57dd01552cd5f755754b35bc155d557d6f040554b35bc154152cd6f0405555f57dd
noncomputable def c819tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444541324225) c819tlrl c819tlrr
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244177402536) c819tll c819tlr
noncomputable def c819trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x541557d60f8aad1b2d91a0155969b49805555f583e000ad325438002beaf50e01540000c080001b2d302000a0001438002e6af50e
noncomputable def c819trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaabbeaf5562aa0fabd55a0a83eaf556baa0fabd55a0ad1b2d94a01552cd60f95054b3583e55d52cd60faead1b2d94a
noncomputable def c819trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474606094398) c819trll c819trlr
noncomputable def c819trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa0d96555aeabe6af5562aa0d96555a0a83659556baa19abd558aabe6af556baaefabd558aa866af55682a19abd55a0abe6af556
noncomputable def c819trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x157565b2ceb000a001b2ac05565b2ceb541596cb3ad57565b2d6682aed96555aeabb659556541596cb59800065a6483
noncomputable def c819trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733288437078) c819trrl c819trrr
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125666134) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474594822109) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb2036659ad5f5cb659abdf579b2d699396980030000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c819t⟩
theorem c819tlll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlll.values = true := by
  decide +kernel
theorem c819tllr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tllr.values = true := by
  decide +kernel
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125667496) c819tlll c819tllr (by decide +kernel) c819tlll_closed c819tllr_closed
theorem c819tlrl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlrl.values = true := by
  decide +kernel
theorem c819tlrr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlrr.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444541324225) c819tlrl c819tlrr (by decide +kernel) c819tlrl_closed c819tlrr_closed
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244177402536) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trll.values = true := by
  decide +kernel
theorem c819trlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trlr.values = true := by
  decide +kernel
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474606094398) c819trll c819trlr (by decide +kernel) c819trll_closed c819trlr_closed
theorem c819trrl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trrl.values = true := by
  decide +kernel
theorem c819trrr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trrr.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733288437078) c819trrl c819trrr (by decide +kernel) c819trrl_closed c819trrr_closed
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125666134) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474594822109) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c820M : Machine 4 := unpackMachine4 1035181577
noncomputable def c820tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f0bb659aa82c2ed966aa210bb659aa8bde0d966aa0b783659aa885e0d966aa005bb659aa88420d966aa00583659aa82c20d966aa000000d96940000000060000034c9180000ad966aa2f083659aa8
noncomputable def c820tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x160f7bef04b083defbc100012cd5e5400055ef79500019abde54002bdefbc100019abca040003def281000157bca04000000328185eed966aa2f7bb659aa80000648ca040003def795
noncomputable def c820tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789123013288) c820tllll c820tlllr
noncomputable def c820tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x210855efbc1016157bef04b0855efbc1bdeef7bef04b7bbdefbc185eef7bef04002d5efbc1842ef7bef0405bbdefbc12c2ef7bef061783defbc1bc20f7bef04b783defbc1bde0f7bef06f0bbdefbc1
noncomputable def c820tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c219abef0610866afbc1000b9abef0617bd5efbc1bdef57bef0405866afbc1bc2f57bef04b0bd5efbc1842f57bef06f7855efbc12de157bef0617855efbc1016f57bef04b7bd5efbc1
noncomputable def c820tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232053001153) c820tllrl c820tllrr
noncomputable def c820tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269955161025) c820tlll c820tllr
noncomputable def c820tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f084b35bc12c212cd6f061084b35bc1000b2cd6f0617be6afbc1bdef9abef040584b35bc1bc2f9abef04b0be6afbc1842f9abef06f7866afbc12de19abef0617866afbc1016f9abef04b7be6afbc1
noncomputable def c820tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8420f7bdf76f083def7dd0160f7bdf76f7bcb35bc1000af7bdf74b083def7dd2def2cd6f0610bcb35bc1bc2f2cd6f0405bcb35bc185e12cd6f06f784b35bc12c2f2cd6f0617bcb35bc1
noncomputable def c820tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788205362113) c820tlrll c820tlrlr
noncomputable def c820tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x842157bdf76f0855ef7dd016157bdf76f7bbdef7dd000b57bdf74b0855ef7dd2deef7bdf7610bbdef7ddbc2ef7bdf7405bbdef7dd85e0f7bdf76f783def7dd2c2ef7bdf7617bbdef7dd
noncomputable def c820tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84219abdf76f0866af7dd01619abdf76f7bd5ef7dd000b9abdf74b0866af7dd2def57bdf7610bd5ef7ddbc2f57bdf7405bd5ef7dd85e157bdf76f7855ef7dd2c2f57bdf7617bd5ef7dd
noncomputable def c820tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788216608733) c820tlrrl c820tlrrr
noncomputable def c820tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788191442909) c820tlrl c820tlrr
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232070564801) c820tll c820tlr
noncomputable def c820trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb784b357dd84212cd5f76f084b357dd01612cd5f76f7be6af7dd000b2cd5f74b084b357dd2def9abdf7610be6af7ddbc2f9abdf7405be6af7dd85e19abdf76f7866af7dd2c2f9abdf7617be6af7dd
noncomputable def c820trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab46cb646805565a6d26000a0001438055000030200006cb4c08002b4c950e85ef2cd5f76f0bcb357dd2def2cd5f74b0bcb357ddbde12cd5f7405bcb357dd842f2cd5f76f7bcb357dd
noncomputable def c820trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300033849309) c820trlll c820trllr
noncomputable def c820trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85eef7be0faf7bbdef83ebc2ef7be0f8b0bbdef83e842ef7be0f8b7bbdef83ebde0f7be0f8b783def83e85e0f7be0fa1083def83e0160f7be0f8b083def83ebc20f7be0f805bbdef83e
noncomputable def c820trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85ef57be0faf7bd5ef83ebc2f57be0f8b0bd5ef83e842f57be0f8b7bd5ef83ebde157be0f8b7855ef83e85e157be0fa10855ef83e016157be0f8b0855ef83ebc2157be0f805bd5ef83e
noncomputable def c820trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761198654) c820trlrl c820trlrr
noncomputable def c820trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736032830) c820trll c820trlr
noncomputable def c820trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cb3583e85ef9abe0faf7be6af83ebc2f9abe0f8b0be6af83e842f9abe0f8b7be6af83ebde19abe0f8b7866af83e85e19abe0fa10866af83e01619abe0f8b0866af83ebc219abe0f805be6af83e
noncomputable def c820trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdef2cd60fa0ad1b2d94a2def2cd60fa10bcb3583ebc2f2cd60fa17bcb3583e016f2cd60fa1784b3583ebde12cd60faf084b3583e2c212cd60fa1084b3583e2de12cd60f8b0bcb3583e
noncomputable def c820trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23701182526) c820trrll c820trrlr
noncomputable def c820trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85eed96555af7bb659556bc2ed965558b0bb659556842ed965558b7bb659556bde0d965558b78365955685e0d96555a10836595560160d965558b083659556bc20d96555805bb659556
noncomputable def c820trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85d596cb3aef7565b2cebbc1596cb3acb0565b2ceb841596cb3acb7565b2ceb000a001b2aef7565b2d660001969920cb7565b2d66841596cb59af0565b2d6685d596cb59805565b2ceb
noncomputable def c820trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757363060070) c820trrrl c820trrrr
noncomputable def c820trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207563761994) c820trrl c820trrr
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778762302) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788234172381) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb2036659ae5b2cd5f57bdef79b2d699396980030000), (unpackWindows 23 3 5 0x17bde17b96f7bc2f085cb0b80b7bde10bc0b785e10842058400585eea85d45baaf05420a2c1402a80028000), c820t⟩
theorem c820tllll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tllll.values = true := by
  decide +kernel
theorem c820tlllr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlllr.values = true := by
  decide +kernel
theorem c820tlll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789123013288) c820tllll c820tlllr (by decide +kernel) c820tllll_closed c820tlllr_closed
theorem c820tllrl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tllrl.values = true := by
  decide +kernel
theorem c820tllrr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tllrr.values = true := by
  decide +kernel
theorem c820tllr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232053001153) c820tllrl c820tllrr (by decide +kernel) c820tllrl_closed c820tllrr_closed
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269955161025) c820tlll c820tllr (by decide +kernel) c820tlll_closed c820tllr_closed
theorem c820tlrll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlrll.values = true := by
  decide +kernel
theorem c820tlrlr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlrlr.values = true := by
  decide +kernel
theorem c820tlrl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788205362113) c820tlrll c820tlrlr (by decide +kernel) c820tlrll_closed c820tlrlr_closed
theorem c820tlrrl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlrrl.values = true := by
  decide +kernel
theorem c820tlrrr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlrrr.values = true := by
  decide +kernel
theorem c820tlrr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788216608733) c820tlrrl c820tlrrr (by decide +kernel) c820tlrrl_closed c820tlrrr_closed
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788191442909) c820tlrl c820tlrr (by decide +kernel) c820tlrl_closed c820tlrr_closed
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232070564801) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trlll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trlll.values = true := by
  decide +kernel
theorem c820trllr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trllr.values = true := by
  decide +kernel
theorem c820trll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300033849309) c820trlll c820trllr (by decide +kernel) c820trlll_closed c820trllr_closed
theorem c820trlrl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trlrl.values = true := by
  decide +kernel
theorem c820trlrr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trlrr.values = true := by
  decide +kernel
theorem c820trlr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761198654) c820trlrl c820trlrr (by decide +kernel) c820trlrl_closed c820trlrr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736032830) c820trll c820trlr (by decide +kernel) c820trll_closed c820trlr_closed
theorem c820trrll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trrll.values = true := by
  decide +kernel
theorem c820trrlr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trrlr.values = true := by
  decide +kernel
theorem c820trrl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23701182526) c820trrll c820trrlr (by decide +kernel) c820trrll_closed c820trrlr_closed
theorem c820trrrl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trrrl.values = true := by
  decide +kernel
theorem c820trrrr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trrrr.values = true := by
  decide +kernel
theorem c820trrr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757363060070) c820trrrl c820trrrr (by decide +kernel) c820trrrl_closed c820trrrr_closed
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207563761994) c820trrl c820trrr (by decide +kernel) c820trrl_closed c820trrr_closed
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778762302) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788234172381) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 1035189577
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00200f0803f100ff700020f3c000fc000c030f0033c000f1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333ccc3cce300cc30330c038cf0e03f0b0fc23003830ce
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 1035197577
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4b357950000f48ca040003f357950000000ca055a83659aa856aed966aa0000192328156af57e6aa0002d5f9aa856a157e6aa000055e91800000000060000034c918000000365a50002b659aa8
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6cb4c08002800050ebab52cd5f74aad4b357dd82b52cd5f74055000030282b4fcd5f76ead4b35bc12ab4fcd5f74aad4b35bc182b4fcd6f06ead3f35bc182b52cd6f06ead3f357dd
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733700381633) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56a157e55595abd5f955682b46cb652a0ad4b3583ebab52cd60faead1b2d94abab4fcd60f8aad3f3583e82b4fcd60f805565a6d26000b57a5438aad1b2d91a01559abf498aad4b3583e
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd41596cb3af57565b2cebd5d59abf3ac05566afcebd4159abf3ac05565b2ceb00019abd20f57565b2d660001969920f57566afd6656aed96555b50566afd66d41596cb5980028006cab
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488263157078) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726439182) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3659abf2036659abf35cb659abcd96d5e9699396980030000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733700381633) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488263157078) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726439182) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 1035053597
noncomputable def c823tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b360b772c36cd82ddcb0db37d5d72c0002f575cb02b37d5d72c3cedf575cb0db3755d72c0002d575cb02b3755d72c0000557518000000000600000762918000000376253cedd575cb0
noncomputable def c823tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf3a555d579000975755e42b2555d5793cef02ddcb8002555d57936c955755e42b3c0b772e36cf7575cb8f3bdd5d72e3cef5575cb82b3d55d72e36cf5575cb82b3dd5d72e36cf02ddcb8
noncomputable def c823tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4186925030576) c823tlll c823tllr
noncomputable def c823tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x679cbae65b5de72eb996d66d8bae65b40002eb99150158bae65b5db62eb996d0001148ca07ce902dd5e40000000ca04ac902dd5e4db25d5d5793ce975755e4db240b757900002ea3281
noncomputable def c823tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x679d6ee77e5de75bb9df966d96ee77e5de72eb9df901596ee77e5db65bb9df976d8bae77e40562eb9df966d8bae77e59e75bb996d66d96ee65b5db65bb996d779d6ee65b59e72eb9df9
noncomputable def c823tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23181629805) c823tlrl c823tlrr
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741273458148) c823tll c823tlr
noncomputable def c823trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b3c0b75cbb6cf02dd72edb3dd5d5cbbcef557572e2b3dd5d5cbbcef757572e2b3d55d5cbbcef0000b1a01586ec7c98002d57560e000a0001838002f62960e000bd5d583b6cf557572e
noncomputable def c823trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf3bc0002d68acdd575666779d6eafd59db65babf56679d6eafd5b6cf0000b5a01596eafd599e72eabf56779cbaafd599b62eabf562b3c0375d180562eabf5676d8baafd599b65babf56
noncomputable def c823trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4187327682350) c823trll c823trlr
noncomputable def c823trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6ec520c0028006eb3679c005bdd99b60016f7676d8005bdd9de70016f76f3b60b75998acd82dd666db360b7599b6cdf575666f3b755d5998acdf575666f3b7d5d59999e70006f76
noncomputable def c823trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x679c005bbedde70016efb66d8005bbed9e75babacb779d6eaeb2ddb60016efb66d96eaeb2dde72eabacb01596eaeb2ddb62eabacb0158baaeb2d9b62eabacb679cbaaeb2ddb65babacb
noncomputable def c823trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48937675) c823trrl c823trrr
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766104839782) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085449986) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7406e8016eaeb55d4dd8dbab5d57d8a40030000), (unpackWindows 13 3 5 0x79dedb3c567bceded9b2b36ef399e73b6c66d802b00028000), c823t⟩
theorem c823tlll_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlll.values = true := by
  decide +kernel
theorem c823tllr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tllr.values = true := by
  decide +kernel
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4186925030576) c823tlll c823tllr (by decide +kernel) c823tlll_closed c823tllr_closed
theorem c823tlrl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlrl.values = true := by
  decide +kernel
theorem c823tlrr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlrr.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23181629805) c823tlrl c823tlrr (by decide +kernel) c823tlrl_closed c823tlrr_closed
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741273458148) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trll_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trll.values = true := by
  decide +kernel
theorem c823trlr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trlr.values = true := by
  decide +kernel
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4187327682350) c823trll c823trlr (by decide +kernel) c823trll_closed c823trlr_closed
theorem c823trrl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trrl.values = true := by
  decide +kernel
theorem c823trrr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trrr.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48937675) c823trrl c823trrr (by decide +kernel) c823trrl_closed c823trrr_closed
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766104839782) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085449986) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1035069597
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04aac829bba82ab80a6eec0aa8029bba8000000006000006de91800000036de50aa9829bba8
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3380002868002800050e000bb7a54380555377cf101554dde704055537784d01554dde1940550000302
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5718001b9b8aa9829b55e2ab20a6d57b2ae0000a522ab8036d8fa0ae0000a529ab80002948aa8029b55e
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x571800537cd5350014df3565400537cc0028006dab54d400539b95950014e6e00006dbd20d5050014df3
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444451274350) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22845783590) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa6c06d801436dfb7a40030000), (unpackWindows 11 3 5 0x5570aac95532aa0ae315952a6a541402a80028000), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444451274350) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22845783590) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 1035093597
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d232810001780ca04aae5e9bbb02ab37a6eea0aae029bbb00000000ca040005e5b794000bbbc2ea000042f0180000000006000006de91800000036de50aac829bba8
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab8036d8f8aae5e5b63ee33800028680551b6fe2601552dbf898002ede950e000b0bc1438055000030201554dde1940555377cf1000a0001438002eef050e
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98662421) c825tll c825tlr
noncomputable def c825trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5719bbcb9b95950014e6e2ab37a6d5795c60006e6e57190bcb9bb2ae5e17a52cab94dde94b8ce5377a4a01554dde50b8ce5e17a4acab80002948aac829b55e
noncomputable def c825trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5655bbd37cd5c66ef4df3571800537cd59542f4df357190bd37cc002c2f2dab000bbbcb6ac0004b6f4835655bbd39b80001b6f483000a001b6ad5950014df3
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483176103534) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915676482) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2f4d829bbcb6036e9bbde17dde90bd000a6ef285e5bbc21784b6f36dfb7a40030000), (unpackWindows 7 3 5 0x5570aacab8c565402a80028000), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98662421) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trl.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trr.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483176103534) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915676482) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 1035117597
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf48ca04aae5e5bbb02ab80a6eec000000032810001786de50aac829bba8000000006000006de91800000036de50aacde9bba8
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaae00db63ee33800028680551b6fe2601550dbf898002800050e01552ddf3c40555377cf101540000c08002ede950e
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22904535141) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5655bbcb9b8aacde9b55e5718001b9b95c66ef0e6ecab94dde948aacde5b55ee3394dde50b2ae5377a4acab80002948aac829b55e
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15956ef4df35719bbcb7cd5950014df3571800537cc0028006dab5655bbd39b80001b6f48300010dbd20c002eef0dab
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483105980014) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734001215038) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x17a6c14dde5bbc36036e9bbeef40029bbcb778436f36dfb7a40030000), (unpackWindows 7 3 5 0x5570aacab8c565402a80028000), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22904535141) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483105980014) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734001215038) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1035149597
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04aac829bba82ab80a6eec0aa8829bba8000000006000006de91800000036de50aa9829bba8
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3380002868002800050e000bb7a54380555377cf101554dde71405553779cd01554dde3940550000302
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5718001b9b8aa9829b55e2ab20a6d57b2ae0000a522ab8036d8fa2ae0000a529ab80002948aa8829b55e
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x571800537cd5350014df3565400537cc0028006dab54d400539b95950014e6e00006dbd20d5150014df3
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746241646) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22845783590) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa6c06d801436dfb7a40030000), (unpackWindows 11 3 5 0x5570aac95532aa2ae315952a6a545402a80028000), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746241646) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22845783590) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1035173597
noncomputable def c828tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x92b31bc6ea24a946f1ba8caa51bc6ea0aacc6f1ba80000036de50002c6f1ba8000000006000006de918000011bc4600aa946f1ba8
noncomputable def c828tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcaa40a6eea32aceef1ba82aa40a6eea24a9029bba8caa5bbc6ea0aaceef1ba8000bbbc6ea0aa96ef1ba892a5bbc6ea24aceef1ba8
noncomputable def c828tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482353343400) c828tlll c828tllr
noncomputable def c828tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x565578df3240005e37895015578df3255255e37cc90000000ca040003d2328192b20a6eea32ac829bba82ab80a6eec00005e23281
noncomputable def c828tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555377cf101554dde39552553778e556554dde3955255e378e554954ddf3255955377cc9015578de3955955e378e5
noncomputable def c828tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22904536265) c828tlrl c828tlrr
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733502618536) c828tll c828tlr
noncomputable def c828trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x565578de518aae00db63e015578de5195255e37946000bbbc543b8ce0000a1a000a0001438002ede950e000b1bc54380551b6fe26
noncomputable def c828trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24acc6f155e92a51bc557b2a946f155e2ab31bc557b2ae0000a5254954dde519595537794692b80002948aa946f155e
noncomputable def c828trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22904535366) c828trll c828trlr
noncomputable def c828trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ab20a6d578aa9029b55e92a40a6d57b2a9029b55e2ab3bbc557a4aceef155e2aa5bbc557a4a96ef155ecaa5bbc557b2aceef155e
noncomputable def c828trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15c60014df3000a001b6ad5250014df3565400537cd5950014e6ecab20a6d5795c60006e6e549400539b80001b6f483
noncomputable def c828trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520209012062) c828trrl c828trrr
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482353341790) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa6c06dd377bc6e0053778c6f136dfb7a40030000), (unpackWindows 13 3 5 0x155ccab32564aace55292a455495c62b2a549402a80028000), c828t⟩
theorem c828tlll_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tlll.values = true := by
  decide +kernel
theorem c828tllr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tllr.values = true := by
  decide +kernel
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482353343400) c828tlll c828tllr (by decide +kernel) c828tlll_closed c828tllr_closed
theorem c828tlrl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tlrl.values = true := by
  decide +kernel
theorem c828tlrr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tlrr.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22904536265) c828tlrl c828tlrr (by decide +kernel) c828tlrl_closed c828tlrr_closed
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733502618536) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trll_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trll.values = true := by
  decide +kernel
theorem c828trlr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trlr.values = true := by
  decide +kernel
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22904535366) c828trll c828trlr (by decide +kernel) c828trll_closed c828trlr_closed
theorem c828trrl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trrl.values = true := by
  decide +kernel
theorem c828trrr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trrr.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520209012062) c828trrl c828trrr (by decide +kernel) c828trrl_closed c828trrr_closed
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482353341790) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c829M : Machine 4 := unpackMachine4 1035181597
noncomputable def c829tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xccb20a6eea0b9c829bba82cb20a6eea3399029bba82ab20a6eea252c829bba82e640a6eea2529029bba8cca40a6eea000000db794000000006000006de91802ca40a6eea2599029bba8
noncomputable def c829tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcca518c7324b994631cc92ca518c7324002c631cc9016518c73265294631cc9000178c62540004631281000118c62540000003281ce720a6eea0aae029bbb00000f48ca04002eef1ca9
noncomputable def c829tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2584633523112) c829tllll c829tlllr
noncomputable def c829tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcca578c7324b995e31cc92ca578c7324002de31cc9016578c73265295e31cc9967318c732732cc631cc92e7318c7324b2cc631cc9ce6518c732405cc631cc994b318c732739cc631cc9
noncomputable def c829tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25296ef1cc9cca5bbc73240596ef1cc9ce7378c7324002eef1cc92ca5bbc732732cde31cc92e7378c7324b2cde31cc9ce6578c732405cde31cc994b378c732659cde31cc9
noncomputable def c829tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583790034121) c829tllrl c829tllrr
noncomputable def c829tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583764868297) c829tlll c829tllr
noncomputable def c829tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcca54ddf324b995377cc92ca54ddf32739ceef1cc901654ddf3265295377cc92e73bbc732652ceef1cc9ccb3bbc732405ceef1cc99665bbc73273996ef1cc92cb3bbc732659ceef1cc9
noncomputable def c829tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcca518c6394b9946318e52ca518c6394002c6318e5016518c639652946318e596734ddf32732cd377cc92e734ddf324b2cd377cc9ce654ddf32405cd377cc994b34ddf32739cd377cc9
noncomputable def c829tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583778786505) c829tlrll c829tlrlr
noncomputable def c829tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcca578c6394b995e318e52ca578c6394002de318e5016578c63965295e318e5967318c639732cc6318e52e7318c6394b2cc6318e5ce6518c639405cc6318e594b318c639739cc6318e5
noncomputable def c829tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25296ef18e5cca5bbc63940596ef18e5ce7378c6394002eef18e52ca5bbc639732cde318e52e7378c6394b2cde318e5ce6578c639405cde318e594b378c639659cde318e5
noncomputable def c829tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583790033125) c829tlrrl c829tlrrr
noncomputable def c829tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583764867301) c829tlrl c829tlrr
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797101202633) c829tll c829tlr
noncomputable def c829trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a54dde39732953778e501654dde39739ceef18e501554dde394b2953778e52e73bbc639652ceef18e5ccb3bbc639405ceef18e59665bbc63973996ef18e52cb3bbc639659ceef18e5
noncomputable def c829trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb7a543b8ce0000a1a01540000c0b39cd3778e501554ddf3c4002800050e2e734dde39652cd3778e5ccb34dde39405cd3778e596654dde39739953778e52cb34dde39659cd3778e5
noncomputable def c829trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797072390373) c829trlll c829trllr
noncomputable def c829trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xccb318c6518b9cc6319462cb318c651b3994631946017318c651a52cc6319462e6518c651a5294631946cca518c651805946319462ab8036d8f8002c6319462ca518c651a5994631946
noncomputable def c829trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x252cde31946ccb378c651805cde31946966578c651b3995e319462cb378c651a5295e31946cca578c65180595e31946ce7318c6518002de319462ca578c6518b995e31946
noncomputable def c829trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2584704391494) c829trlrl c829trlrr
noncomputable def c829trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22845783590) c829trll c829trlr
noncomputable def c829trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xccb3bbc6518b9ceef19462cb3bbc651b3996ef19460173bbc651a52ceef19462e65bbc651a5296ef1946cca5bbc65180596ef1946967378c651b39cde319462ca5bbc651a5996ef1946
noncomputable def c829trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb9cd37794696734dde51a52cd37794601734dde518b2cd377946ccb34dde518b99537794696654dde51a5295377946ce73bbc6518b295377946cca54dde51b3995377946
noncomputable def c829trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2584747120966) c829trrll c829trrlr
noncomputable def c829trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96720a6d57b39c829b55eccb20a6d578b2c829b55e94b20a6d578b9c829b55ece640a6d578b99029b55e96640a6d57a529029b55e92b8000294b2ae0000a52cca40a6d578aac829b55e
noncomputable def c829trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33950014df3571800537cd5950014df3949400537cf3250014df3965400537cf3950014e6e00006dbd20d5950014e6e949400539bb3250014e6e965400539b80028006dab
noncomputable def c829trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496259260014) c829trrrl c829trrrr
noncomputable def c829trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546790984006) c829trrl c829trrr
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798023162182) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797101201637) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa6c06dd3770029bbc6f18c63136dfb7a40030000), (unpackWindows 25 3 5 0x155cce732ce4b9ce65994b25964aac80b9ce652cc8b99665294a459480592b8cce552ca9595664a949402a80028000), c829t⟩
theorem c829tllll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tllll.values = true := by
  decide +kernel
theorem c829tlllr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlllr.values = true := by
  decide +kernel
theorem c829tlll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2584633523112) c829tllll c829tlllr (by decide +kernel) c829tllll_closed c829tlllr_closed
theorem c829tllrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tllrl.values = true := by
  decide +kernel
theorem c829tllrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tllrr.values = true := by
  decide +kernel
theorem c829tllr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583790034121) c829tllrl c829tllrr (by decide +kernel) c829tllrl_closed c829tllrr_closed
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583764868297) c829tlll c829tllr (by decide +kernel) c829tlll_closed c829tllr_closed
theorem c829tlrll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrll.values = true := by
  decide +kernel
theorem c829tlrlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrlr.values = true := by
  decide +kernel
theorem c829tlrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583778786505) c829tlrll c829tlrlr (by decide +kernel) c829tlrll_closed c829tlrlr_closed
theorem c829tlrrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrrl.values = true := by
  decide +kernel
theorem c829tlrrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrrr.values = true := by
  decide +kernel
theorem c829tlrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583790033125) c829tlrrl c829tlrrr (by decide +kernel) c829tlrrl_closed c829tlrrr_closed
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583764867301) c829tlrl c829tlrr (by decide +kernel) c829tlrl_closed c829tlrr_closed
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797101202633) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trlll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trlll.values = true := by
  decide +kernel
theorem c829trllr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trllr.values = true := by
  decide +kernel
theorem c829trll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797072390373) c829trlll c829trllr (by decide +kernel) c829trlll_closed c829trllr_closed
theorem c829trlrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trlrl.values = true := by
  decide +kernel
theorem c829trlrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trlrr.values = true := by
  decide +kernel
theorem c829trlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2584704391494) c829trlrl c829trlrr (by decide +kernel) c829trlrl_closed c829trlrr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22845783590) c829trll c829trlr (by decide +kernel) c829trll_closed c829trlr_closed
theorem c829trrll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrll.values = true := by
  decide +kernel
theorem c829trrlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrlr.values = true := by
  decide +kernel
theorem c829trrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2584747120966) c829trrll c829trrlr (by decide +kernel) c829trrll_closed c829trrlr_closed
theorem c829trrrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrrl.values = true := by
  decide +kernel
theorem c829trrrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrrr.values = true := by
  decide +kernel
theorem c829trrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496259260014) c829trrrl c829trrrr (by decide +kernel) c829trrrl_closed c829trrrr_closed
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546790984006) c829trrl c829trrr (by decide +kernel) c829trrl_closed c829trrr_closed
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798023162182) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797101201637) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 1035197597
noncomputable def c830tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x92b920029bba8cab920029bba8cab99dde3bba801559dde3bba892b99dde3bba8e3399dde3bba8cab92dde3bba800000dde3b79492b92dde3bba8000008ede918000000000001800000036de918000000000db794e3392dde3bba8
noncomputable def c830tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xe495c05377cc95655c05377cc9e655cbc777cc9e495cbc777cc95655cbc777cc95719cbc777cc900000000032810155cdde3bbb00155c0029bbb0cab990029bba8015590029bba892b990029bba8e33990029bba800000dbd23281
noncomputable def c830tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3997351834925992) c830tlll c830tllr
noncomputable def c830tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xaa05377cf1000aa000003025719c053778e55655c053778e5e655c053778e5000aabc777cf1000aa053778e5e655cbc7778e55719cbc7778e5e495cbc7778e55719c05377cc9000aabc7778e55655cbc7778e5e495c053778e5
noncomputable def c830tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5655c05377946e655c053779465719cbc7779465655cbc777946e655cbc777946e495c053779460155cdde3b63e000aabc76fe260155c000db63e5719c00000a1a0000536de950e000058ede950e000aa01b6fe26e495cbc777946
noncomputable def c830tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837774) c830tlrl c830tlrr
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4052095572868297) c830tll c830tlr
noncomputable def c830trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xe33920029b55e015590029b55e92b920029b55ecab99dde3b55ee3399dde3b55ecab920029b55e01559dde3b55ecab92dde3b55ee3392dde3b55ee655c00000a52e495c00000a525655c00000a5292b92dde3b55e92b99dde3b55e
noncomputable def c830trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5732aa6ef1e6e6732aa6ef1e6e6724aa6ef1e6e2ab8c8eef1e6e5724aa6ef1e6e2ab2aa6ef1e6e5732a8eef1e6e6724a8eef1e6e2ab2a8eef1e6e2ab8c00006e6ecab990029b55ee33990029b55e5724a8eef1e6e6732a8eef1e6e
noncomputable def c830trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2581210923119966) c830trll c830trlr
noncomputable def c830trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2ab2a8eef1df35732a8eef1df35724a8eef1df3000058eef1dab00005a6ef1dab6724a8eef1df300000bc76f4836732a00014e6e0000001b6f4832ab2a00014e6e5724a00014e6e6724a00014e6e5732a00014e6e0000500006dab
noncomputable def c830trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6732a00014df32ab8c00014df32ab2a00014df35724a00014df36724a00014df35732a00014df35732aa6ef1df36732aa6ef1df36724aa6ef1df32ab8c8eef1df35724aa6ef1df32ab2aa6ef1df32ab8ca6ef1df3
noncomputable def c830trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1815476484120051) c830trrl c830trrr
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 751570537881198) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1532289799911750) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x29bdde3b000db05377bc77700014a6ef18eef1bc76f01b6f8ede936de90000600000), (unpackWindows 21 4 5 0x5719ce655c5655ce495c0155ce3399cab9992b9901559e3392cab9292b922ab8c6732a5732a2ab2a6724a5724a000aa0000500000), c830t⟩
theorem c830tlll_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tlll.values = true := by
  decide +kernel
theorem c830tllr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tllr.values = true := by
  decide +kernel
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3997351834925992) c830tlll c830tllr (by decide +kernel) c830tlll_closed c830tllr_closed
theorem c830tlrl_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tlrl.values = true := by
  decide +kernel
theorem c830tlrr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tlrr.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837774) c830tlrl c830tlrr (by decide +kernel) c830tlrl_closed c830tlrr_closed
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4052095572868297) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trll_closed : every (GhostNGram.checkLocal c830M c830S 3) c830trll.values = true := by
  decide +kernel
theorem c830trlr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830trlr.values = true := by
  decide +kernel
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 3) c830trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2581210923119966) c830trll c830trlr (by decide +kernel) c830trll_closed c830trlr_closed
theorem c830trrl_closed : every (GhostNGram.checkLocal c830M c830S 3) c830trrl.values = true := by
  decide +kernel
theorem c830trrr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830trrr.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1815476484120051) c830trrl c830trrr (by decide +kernel) c830trrl_closed c830trrr_closed
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 3) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 751570537881198) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 3) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1532289799911750) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 1099053377
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c008c0e00cc0cd00c000c03c4002
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 1099053577
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf333c3b0c23038c33cc080cdc00833c00c003c03c40c2
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 8779061217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc023038c3300340cd00c003103c7002
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 21579061217
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c40f1c3c4cf000c00f0c3c3cf0
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc0340cdc337ff10fc73f13fc400d
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec008c02c03bfcd0f373cd3f34002
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ff033333bcce00ccc33
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 1099093217
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf0c23038f0e033700200c033003c7302
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 8779101217
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330c3cf0e3308c0e30cf002cc080f100c033103370c2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 21579101217
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33430cd0f3c403f100c340331003c40cf0000c000f0030c430f1
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3302c030b030230c0bc302c3008cc02c0008c002f000bcc02
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c38f30e330383c0e3f038c00e0c03bccc20c30b0cc20f308f00e
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00cfcfc3330cccf3333c0cccc330f338c0330c0cc3c33
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1099109217
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf333038f0e00cc302cc080cd00c00f1c00b0c2
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 1099117217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cccc0e3c38c33c00b30200c00f103370c2
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1099173217
noncomputable def c840tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2689ae2b8a0000aeaae2826862e2b8a02a26b8ae281889ae2b8a0000ab8ae280a862e2b8a0000000006000002e2b18000006aac6018862e2b8a0
noncomputable def c840tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55715950000035565400045632810001558ca0400045715956226eaae282689baab8a06218eaae2826863aab8a02a26eaae2800000003281
noncomputable def c840tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723226638496) c840tlll c840tllr
noncomputable def c840tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c445715cd44d115c57350c401d59b144d007566c405445715cd431155c66c513455719b1431115c66c513445719b1015155c66c405401d59b1
noncomputable def c840tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2baab40e432c0001c68002800040e000ab8ad0380029aab40e4310075573513401d55cd431155c573513455715cd015007557340540000302
noncomputable def c840tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22638171597) c840tlrl c840tlrr
noncomputable def c840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22621395377) c840tll c840tlr
noncomputable def c840trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c401d562e44d007558b90c400d562e44d003558b805401d562e431155c58b9134557162e431115c58b9134457162e015155c58b805400d562e
noncomputable def c840trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26861aab4462a266aad11a689ae2b4462a186aad1198861aab4469a18b8ad118a89ae2b44644ec0001ce8a862e2b4466218b8ad119889ae2b446
noncomputable def c840trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1154004027194) c840trll c840trlr
noncomputable def c840trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26860006b562a18003ad5a689baab4462a18001ad598860006b569a18eaad118a89baab4469a266aad118a863aab4466218eaad119889baab446
noncomputable def c840trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1889800eadb9a26003ab6d886000eadb9a18003ab6ca89800eadb9a26003ad580028006aa39a18003ad58a89800eb566226003ad58a86000eadb
noncomputable def c840trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685237853014) c840trrl c840trrr
noncomputable def c840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1686205281350) c840trl c840trr
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22621394478) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xea80d5aae315c40073aab3556b8ac0030000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c840t⟩
theorem c840tlll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlll.values = true := by
  decide +kernel
theorem c840tllr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tllr.values = true := by
  decide +kernel
theorem c840tll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723226638496) c840tlll c840tllr (by decide +kernel) c840tlll_closed c840tllr_closed
theorem c840tlrl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlrl.values = true := by
  decide +kernel
theorem c840tlrr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlrr.values = true := by
  decide +kernel
theorem c840tlr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22638171597) c840tlrl c840tlrr (by decide +kernel) c840tlrl_closed c840tlrr_closed
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22621395377) c840tll c840tlr (by decide +kernel) c840tll_closed c840tlr_closed
theorem c840trll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trll.values = true := by
  decide +kernel
theorem c840trlr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trlr.values = true := by
  decide +kernel
theorem c840trl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1154004027194) c840trll c840trlr (by decide +kernel) c840trll_closed c840trlr_closed
theorem c840trrl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trrl.values = true := by
  decide +kernel
theorem c840trrr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trrr.values = true := by
  decide +kernel
theorem c840trr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685237853014) c840trrl c840trrr (by decide +kernel) c840trrl_closed c840trrr_closed
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1686205281350) c840trl c840trr (by decide +kernel) c840trl_closed c840trr_closed
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22621394478) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 1099189217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333cccf0ecf08c0e30cf302c3080fd00c00f1c0083c2
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1099197217
noncomputable def c842tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb3ac08566e6ceb55b59b9b4ed56d66e405b02159b900000355a5400055b5695000000006000000003281000156a4a0405b55b59b9
noncomputable def c842tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa6ab6c980550000302000a000143aceb000081a016c0855b36ceb02156cd016d56d5b36ceb55b56cdb4ed56d5b36d3b02156cd
noncomputable def c842tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108216330681) c842tlll c842tllr
noncomputable def c842tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb4ec0855cdad3b55b5736016c0855cdaceb0215736b4ec0355cd805b55b5736000b0ab6c9805b00d5736b3ac0355cdaceb55b5736
noncomputable def c842tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d699aadb56759c6ab6d5a7671aadb562da66ab6d5a7670006b56b4ec0002108b670006b56759c001ad58b671aadb56
noncomputable def c842tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086739310658) c842tlrl c842tlrr
noncomputable def c842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728423206) c842tll c842tlr
noncomputable def c842trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2da70ab6d58b6742adb56759d0ab6d5a76742adb562da6dab6d59d69b6adb562d9cdab6d59d6736adb569d9cdab6d5a769b6adb56
noncomputable def c842trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ad48375a60042d5a7698010b5600006ab520e7670010b569da70ab6d58b670010b56759c0042d58b698010b56
noncomputable def c842trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021254683478) c842trll c842trlr
noncomputable def c842trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x759d0ab6b6e769b6adadb000b0ab6b6cb6742adadb9d9cdab6b6cb69b6adadb000adab6b6cb6736adadb759cdab6b6dd69b6adadb
noncomputable def c842trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27698010adb9d9c0042b6cb698010adb75a60042b6cb670010adb2da70ab6b6dd69c2adadb9da70ab6b6dd670010adb
noncomputable def c842trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2707778362075) c842trrl c842trrr
noncomputable def c842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115947) c842trl c842trr
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708407507798) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x215ab6a035400842ad6d5a6ab40030000), (unpackWindows 11 3 5 0x169daceb00b69da6eb4cb69cece759c5b380028000), c842t⟩
theorem c842tlll_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tlll.values = true := by
  decide +kernel
theorem c842tllr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tllr.values = true := by
  decide +kernel
theorem c842tll_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108216330681) c842tlll c842tllr (by decide +kernel) c842tlll_closed c842tllr_closed
theorem c842tlrl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tlrl.values = true := by
  decide +kernel
theorem c842tlrr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tlrr.values = true := by
  decide +kernel
theorem c842tlr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086739310658) c842tlrl c842tlrr (by decide +kernel) c842tlrl_closed c842tlrr_closed
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728423206) c842tll c842tlr (by decide +kernel) c842tll_closed c842tlr_closed
theorem c842trll_closed : every (GhostNGram.checkLocal c842M c842S 2) c842trll.values = true := by
  decide +kernel
theorem c842trlr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842trlr.values = true := by
  decide +kernel
theorem c842trl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021254683478) c842trll c842trlr (by decide +kernel) c842trll_closed c842trlr_closed
theorem c842trrl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842trrl.values = true := by
  decide +kernel
theorem c842trrr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842trrr.values = true := by
  decide +kernel
theorem c842trr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2707778362075) c842trrl c842trrr (by decide +kernel) c842trrl_closed c842trrr_closed
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115947) c842trl c842trr (by decide +kernel) c842trl_closed c842trr_closed
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708407507798) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 1163045217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30b302030b00200c00f10008302
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0ce303830e3c38033
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c844M : Machine 4 := unpackMachine4 2507045257
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e30cc00f03c700200c000c00c4c02
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 2507045337
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3038c3303c40300033002
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 2507045457
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f133c7cf1c0f0c3100c303000f00f1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0f303bc0e30cfc0f
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 2507045537
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x55280001ce8a85000071a42a80001ce80540000302000069dca040004677281000a000103800646319c4001807467100063a319c4000118ceec000000001800000034eec00003a33bb00018001a7100000003281
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c69190aa4631a46552918c691a94a3a31a4642a8e8c691954a3a31a462a1518c691a94a01d1a4642a8074691954a01d1a46a528003a918a85000ea4642a8003a91954a000ea462a140746918a853a31a46
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362771770) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150e8c62ac054000e8ab015007462ac002ba318a3000a001a28c00281d18a3000b18c628c0003a31617000b18cd17800000d1617000a034d17805401d154e0150e8c5538054463154e000ae8cd1780004631617
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c634d0aa46318d3552918c634e94a3a318d342a8e8c634d54a3a318d32a1518c634e94a01d18d342a8074634d54a01d18d3a528003a34ca85000e8d342a8003a34d54a000e8d32a14074634ca853a318d3
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22622181547) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548604238) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46337466034e318ba3103a200380030000), (unpackWindows 7 3 5 0x14a5154a21542a1402a00028000), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362771770) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22622181547) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548604238) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 3787053217
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3038c33003403003c7002
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 3787093217
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3038c33003403003c7002
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 3787173217
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x65280001ce8a86000071a43280001ce805400003020014e8c671400546319c5000a000103800500069c5000069dca040004677281000118ceea000000001800000034eea00003a33ba80000000ca0400501d19c5
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c69190ca4631a46652918c691a94a3a31a464328e8c691994a3a31a462a1918c691a94a01d1a464328074691994a01d1a46a528003a918a86000ea464328003a91994a000ea462a180746918a863a31a46
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362771770) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150e8c62cc054000e8b3015007462cc002ba318a3000a001a28c00281d18a3000b18c628c0003a31517000b18cd17800000d1517000a034d17805401d164e0150e8c5938054463164e000ae8cd1780004631517
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52918c634d0ca46318d3652918c634e94a3a318d34328e8c634d94a3a318d32a1918c634e94a01d18d34328074634d94a01d18d3a528003a34ca86000e8d34328003a34d94a000e8d32a18074634ca863a318d3
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22622181555) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548604494) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46337466034e318ba3103a200380030000), (unpackWindows 7 3 5 0x14a5194a21942a1802a00028000), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362771770) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22622181555) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548604494) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 8907045217
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33033cc0e3c38c33c00b30200c033003c70c2
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 10187045217
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08c02cc080f100c00310cc7002
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3cc333308c0e3c38f33
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 15307045337
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e30cc0f100c000c3033002
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 15307045497
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cc0ff03c700200c0c3cf0f0c0e
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 15307045537
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10a5000071a000a69dd038002c67740e01500000c08000000328100013b8ca04002800040e001ae8c67100004633bb4001a001a7100004677180000000006000001a771800000034eed0006c6319c4
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154a4631a46429518c69194aa4631a465528e8c69190a53a31a4652a8e8c691a94a3a31a46552807469190a501d1a4652a8074691954a000ea46a5280001ce94aa000ea46a528003a91a94a01d1a46
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462973237050) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8546318ab2a14e8c62ac05446318ab2a14003a2ac002ba318a3000b18c628c05401d18ab000118c5a5c054463355e00000345a5ca85463154e2a140019538a853a3154e0150034d57800280068a3
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552918c634e94a46318d3429518c634d54a3a318d3a528e8c634d4aa46318d34294e8c634d54a01d18d3a528074634d0a501d18d35528003a34e94a000e8d352a8074634d4aa3a318d3
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1420023621843) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837436373574) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x233b9a778c66034e318ba3103a200380030000), (unpackWindows 8 3 5 0xa528aa514aa214a2a1402a00028000), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462973237050) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1420023621843) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837436373574) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 16587053217
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc0ef03bc33f037cf130340f100c303033c7002
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 21707045217
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5431ef92e0150f7be4b9128000061a000a67ad038002bdeb40e0150033e4b80003d6328101500000c080003deb1800000000060000019eb1800000000ca04002800040e
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x112831ef83e2a24c7be0fa10831ef83e44a0063e0f8a89018f83e9420c7be0f9128000c83e8420063e0fa108000c83e942000018c8a89000683e942000320fa508018f83e
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890217522) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa89000c7c38420063df0e508000c7c3000af7bde8e108000c7c344a00031f0c0003def597000a0019e8ca893def83e9420f7be0f91283def83e0000033d65c002b1ef7a3
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5431ef7cb0150f7bdf2ca893def7c39420f7bdf0d1283def7c30150063df2d12831ef7c32a24c7bdf0e10831ef7c344a0063df0ca89018f7c39420c7bdf0e1083def7c3
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544769759171) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269955160126) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3def63de063c067800c7bd667ac0030000), (unpackWindows 7 3 5 0x54491284a10842002a00028000), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890217522) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544769759171) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269955160126) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 22987045217
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842000018ca5080000632000a033e4b8002b1ef92e000af7be4b80540000302000a000103800019eb2810000000060000000032810000f7aca04b28000061a
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x164c7be0fa1083def83e8420c7be0fa50831ef83e2ca0c7be0fa508018f83e2ca0063e0f8b28000c83e842000320fa508000c83e8420063e0f8059018f83e
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23890782270) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8420063df0e508018f7c394200031f0cb28000c7c301640031f0c0003def597000a0019e8c00000cf5972ca0f7be0f80593def83e0000c7bd65e108000c7c3
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac7bdf2c002bdef7cb2ca0f7bdf0c0593def7c3000a063df2c05931ef7c38420f7bdf0e50831ef7c30164063df0e10831ef7c32ca0c7bdf0e5083def7c3
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766653298627) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544833067070) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7bd8f7818f019e00300030000), (unpackWindows 6 3 5 0x591650942108400028000), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23890782270) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766653298627) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544833067070) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1035373297
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c000c00c0c3003c00f1
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b03203370cd00cb00e
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 395373397
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00330334c0320c03b000c003c73030000c030300003000cd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1035373597
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040002623281001c04c5352eac0131ab0c33004c6ac000745314d4000a04c6aa0aa9000048cc32400012330c3800018000000000600aa38000180000114c4600aac0131ab0
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa04c5438002c53150e66180000e08055000038256180000e08002800050e561898d6f855752635be165d498d6f85986000391d0154000e475586000391d015498d6f859862635be1
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40064789) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x661800271180552629c4665d400271180550009c4655d400271195860009c46bab114c589b0cc01316262ab114c5898aac0131626bab0000189b0cc0000626bab004c589b0cc4531626
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158600098cb6618002632c00026298bbbaaf14c555b0cbc5315560154002632eeab8131556c32e04c55599862629c4665d498a71195862629c462aae04c5558aabc531556
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474555976774) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365667366) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4531026298a40048000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40064789) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474555976774) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365667366) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1099373597
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c3000f30f1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3333bcce03cf00ec334032c0c8c0e
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 6155397217
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333bcce00cf00ec334032c0c8c0e
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 11915397217
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f0c03800033000c00cd303373030000c03030003c4c032
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 20491397217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038ccef33b03203370cd00cb00e
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 25355397217
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45b0000e07716c000381d0000b7cd85400000032810000b78ca04054000381daa2c05be780002816f9a02a2c05be782d83800018000000000600a8380001800000f5bc602d8b016f9e0
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb62c00030b8a8b016fc2e2a2c00030b8002816f40e000af5bd03aa8b0000c2ec5b00000e08054000038245b00000e0916c2df3ad94550b7ceb671542df3ad9c5b0b7ceb64002800040e
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22596762329) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45b0b7aecfb16c2debb3e4550b7aecfb16c000bb3e0150b7aecfb1542debb3ec550002ecf8054000bb3e4550002ecfaa8b3d6fc2eb62c05bf0b8a8b3d6fc2eb62cf5bf0b916c000bb3e
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6016f5cf0018f5bd73d16c000b7c30000b7adecc054000b7c3c5b0002df0ed8abd6f44e2a20000163ca8abd6f44eaa2a05bd13ad8a816f44eaa2af5bd13ad88000058f
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724374582350) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923532057646) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3d6f02deb7ac0058000), (unpackWindows 13 3 5 0x62d845b16c5aa8b1516b62b5454a8ae2a8455002a00028000), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22596762329) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724374582350) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923532057646) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 25419397217
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3380f3c3ccc0e00cb032c038cce
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 75413297
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33300c00c30000c3ccc3f330c0030333030cc3c33000cc00030c00c33030c0cc33330
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1f33c43cf1c33c7c0f1033c4ccf1c03c7f30c003c7330cf0c30330c3cc30c0f1
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cbc0f2333c8c0323f337fccd303c83ccd33337cccd03337fcf130337c0cdc33373ccd
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc3c330cccc3f030f00c33030c0cc33000ff30e0000f330ecc038330e3cc3800c3
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 139413297
noncomputable def c869tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xab3a69a5a1571a7a580ab3003a5a052b56225455c008bd62acc3a69682950ce7130014339328005d6c4ca2a440003000000000c00a1c0003000004cc0c00a575b1c4c
noncomputable def c869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x31a800da452957a5c5c452800ce1d0003933054002c4cc159ea003691400000c5010003031404a9e96b5a82a70dad6a15c436b5a8571a5ad6a1c5800080d
noncomputable def c869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 45259138432) c869tll c869tlr
noncomputable def c869trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x5280007020050002839c82969ed57200da7b56280369ed58a0a5a7b571a83a5acd9eaa696b34a55ad58c514a7a59e24529ad6c9d9ea0e96b371aa9a5acd
noncomputable def c869trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xa89ad606355c6b582cd5c4022abe2a769eaa595c5a7aa9655c00358ef1a836b37a9eaa5acde852ac4d532c6a0004488528e4d5329ea0dacdeb1aa96b37a
noncomputable def c869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 355666446) c869trl c869trr
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 44368130417) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0x6b5d6ca690e969ea5a0dab133930ce4cc008003000), (unpackWindows 10 2 6 0x571c6a9ea2a72a255c29514a005000), c869t⟩
theorem c869tll_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tll.values = true := by
  decide +kernel
theorem c869tlr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tlr.values = true := by
  decide +kernel
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 45259138432) c869tll c869tlr (by decide +kernel) c869tll_closed c869tlr_closed
theorem c869trl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trl.values = true := by
  decide +kernel
theorem c869trr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869trr.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 355666446) c869trl c869trr (by decide +kernel) c869trl_closed c869trr_closed
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 44368130417) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 203413297
noncomputable def c870tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c03030cc0c30330
noncomputable def c870tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c33300c3ccc3f3300c030030c
noncomputable def c870tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c870tlll c870tllr
noncomputable def c870tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c40cf1c33c400f1ccc30f30cfcc3300f1
noncomputable def c870tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337fcf10f3c73cf13f3c400cd
noncomputable def c870tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c870tlrl c870tlrr
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c870tll c870tlr
noncomputable def c870trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8fccdff3343ccdc3334cccdf33373ccd
noncomputable def c870trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x38ccf2f33cbc0f2300c800f2303c80cf2
noncomputable def c870trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c870trll c870trlr
noncomputable def c870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf330f0cc33330fc0c3c030cc0c30330cc0033cc3bf30e0cc38300e00c3b030eccc3800c3
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c870t⟩
theorem c870tlll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlll.values = true := by
  decide +kernel
theorem c870tllr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tllr.values = true := by
  decide +kernel
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c870tlll c870tllr (by decide +kernel) c870tlll_closed c870tllr_closed
theorem c870tlrl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlrl.values = true := by
  decide +kernel
theorem c870tlrr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlrr.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c870tlrl c870tlrr (by decide +kernel) c870tlrl_closed c870tlrr_closed
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trll.values = true := by
  decide +kernel
theorem c870trlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trlr.values = true := by
  decide +kernel
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c870trll c870trlr (by decide +kernel) c870trll_closed c870trlr_closed
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 395413297
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf100337300cccc3000f100cc03330000c03030cc0c33330
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330c330e3000cc0c3303c8ccf203334cccd300c8300e
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 459413297
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c3cc33300cfc030330c00cc03330000c33030fc0c33330
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4f331fccc400f1fc0c433310c0c730313c0c73331
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cbf032303c8f0f233334c0323c337f0cd03334f032
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf330cc0c3f030cccc30cc38c0033f3cbfcf20c03bc003
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 523413297
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa6807bdc801543dda9100556f76a44545a000f7200028076ca800000000600aa3800018000016cb8600002ef76ca8
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6ed97150000000ca0400065c328100003b65c54aa88076464545a3def720aa6ef7bdc8545bbdef720aa8ef76464
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731905506760) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa8ef726a2000a0001438002db2e50e2aa201c9a88aa8ef7bb352aa201eecd40550f7bb350155bdeecd40550000382
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaa6f7b95b54503dee56caaa0f7b95b5451bdee56d514000395b0155bb662e80550f726d20155bdc9b48aaa007b95b
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832584890) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817028893) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x37bd8f7b00f7bb6476cef7600ed6cb80018000), (unpackWindows 4 3 5 0x2aa202a80028000), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731905506760) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832584890) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817028893) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 715413297
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337330c003c40cf10ccc33330000c3303000cc3300c
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf30cc38c033303ccccf233334c032303c8300e
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 779413297
noncomputable def c875tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c33030fc0c0c330
noncomputable def c875tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0c030330c0c33033c00c00033000c30033300c
noncomputable def c875tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c875tlll c875tllr
noncomputable def c875tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f30c0c0c730310cc33330cc0c30c30cf0c30f30c
noncomputable def c875tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4ccf10c3c40cf1c33c7ccf1
noncomputable def c875tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c875tlrl c875tlrr
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c875tll c875tlr
noncomputable def c875trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33337f0cd033370ccd30337c0cdcc034330dccc34f0cd
noncomputable def c875trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2f00c8f032303cbfccd0f3373ccd3f334c032
noncomputable def c875trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c875trll c875trlr
noncomputable def c875trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cff30e000cf00330cc3b330ef33c8300e3c038f30e
noncomputable def c875trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccc0f3c0ccc00f3c03cfc0f3
noncomputable def c875trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c875trrl c875trrr
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c875t⟩
theorem c875tlll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlll.values = true := by
  decide +kernel
theorem c875tllr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tllr.values = true := by
  decide +kernel
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c875tlll c875tllr (by decide +kernel) c875tlll_closed c875tllr_closed
theorem c875tlrl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlrl.values = true := by
  decide +kernel
theorem c875tlrr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlrr.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c875tlrl c875tlrr (by decide +kernel) c875tlrl_closed c875tlrr_closed
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trll.values = true := by
  decide +kernel
theorem c875trlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trlr.values = true := by
  decide +kernel
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c875trll c875trlr (by decide +kernel) c875trll_closed c875trlr_closed
theorem c875trrl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trrl.values = true := by
  decide +kernel
theorem c875trrr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trrr.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c875trrl c875trrr (by decide +kernel) c875trrl_closed c875trrr_closed
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 843413297
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cfccc333303ccc3300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4f30c0cc33330cfcc330cf1
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf2303cbc0f2300c8fccdff33730320f334cccdf33340ccd0c33730cdc33373ccd
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3300ccf30efcc38330e0c03b300eccc3800f3
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1035413297
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1770ca040000e977152aa201d1170aa8cdb445c0000000ca04aa8cdb36a0000a01d2ea000052ee18000000000600aa380001802aa201cda80002cdb4ba8
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15140e6d9d35450d9b674c0550e978ba0154da5e2e951400039d301540000e08002800050e0154000e8740550e6da450154d9b6914002d2ee50e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57243413) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda5c74bcdb400e936cc039d2ee6cda39b40018000), (unpackWindows 4 3 5 0x2aa202a80028000), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57243413) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 1099413297
noncomputable def c878tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c878tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7330c3cc33f30c30c33c30ccc030030cc0c30330c
noncomputable def c878tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c878tlll c878tllr
noncomputable def c878tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c43cf1cf3c4fcf1c33c4ccf10c3c730f1033c7ccf1
noncomputable def c878tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337f3f10033700cd0cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c878tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c878tlrl c878tlrr
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c878tll c878tlr
noncomputable def c878trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032f00c8fccdff3370032f33343ccd033370ccd333373ccd
noncomputable def c878trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3bc00e0c038f00e333cbccf2303cbc0f2c33c8c00e
noncomputable def c878trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c878trll c878trlr
noncomputable def c878trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf338f0cefc3383ccefcc3830ce0cc3b330e3cc3b30ce
noncomputable def c878trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f3ff338c033003cfc0f3
noncomputable def c878trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c878trrl c878trrr
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c878t⟩
theorem c878tlll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlll.values = true := by
  decide +kernel
theorem c878tllr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tllr.values = true := by
  decide +kernel
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c878tlll c878tllr (by decide +kernel) c878tlll_closed c878tllr_closed
theorem c878tlrl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlrl.values = true := by
  decide +kernel
theorem c878tlrr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlrr.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c878tlrl c878tlrr (by decide +kernel) c878tlrl_closed c878tlrr_closed
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trll.values = true := by
  decide +kernel
theorem c878trlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trlr.values = true := by
  decide +kernel
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c878trll c878trlr (by decide +kernel) c878trll_closed c878trlr_closed
theorem c878trrl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trrl.values = true := by
  decide +kernel
theorem c878trrr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trrr.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c878trrl c878trrr (by decide +kernel) c878trrl_closed c878trrr_closed
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 1291413397
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc033330c003c703300ccc33030000c3003000cc33330
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003ccc0fcc038330eccc38c0f2333c8cccd303340ccd300c8300e
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c880M : Machine 4 := unpackMachine4 3851413397
noncomputable def c880tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x559a000e3400550074ed8faa600010300028074ca8daa6000d110000532e180559a0001031566800018000000000600aa38000180b59a00006036a9800040c
noncomputable def c880tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3fb50e34ed857d438d3b600550e34ed82ed438d3b637b50e34ed82aac01d3b636ab0074ed8ded401d3b63fb50074ed857d401d3b63eab0074ed8
noncomputable def c880tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804501540568) c880tlll c880tllr
noncomputable def c880tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2abe3a776a76af8e9dda9def63a776a7fbd8e9dda957f63a776a40028e9dda901763a776a40000e997150000000ca0400065c32810154000e874bbd8e9dda9
noncomputable def c880tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaab0003a35daac000e8d4aafc69dda9dabf1a776a7eafc69dda9def71a776a7fbdc69dda9000b1a776a405dc69dda92ef71a776a55fdc69dda9
noncomputable def c880tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4307733306793) c880tlrl c880tlrr
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695053412) c880tll c880tlr
noncomputable def c880trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001438002d32e50efed43a77f655f50e9dfd901540000e080550e9dfd92ed43a77f676ab0071a3555ac000e8d4aab0071a35faac01c68d77b50e9dfd9
noncomputable def c880trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbb500719d2ded401c674b7b500039d2fed4000e7495f500039d22aac01d1a880550e999bafaac0001a8956b00006a2daac000da88bb500039d2
noncomputable def c880trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3756754208418) c880trll c880trlr
noncomputable def c880trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdef638d15dbfbd8e34576fabe01d15d805d8e345762ef638d15d95fd80745762abe01d15db7bd8074576017601d15d8bbd8074576fef601d15db6af8074576
noncomputable def c880trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3fb50068b4f01543a22d3d5f50008b4f2ed401a2d3f7b50068b4f2ed40022d3f7b50008b4f2aac0022cdf6ab0008b37faac0022cdffb50008b4f
noncomputable def c880trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1511172294006) c880trrl c880trrr
noncomputable def c880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4377914317266) c880trl c880trr
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4306510035509) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3a6471a007400e34cb80018000), (unpackWindows 19 3 5 0x1f57f6af955f57f7fdef7bd977b0176ab5beab6d562aacafabfb56f6a2ed402a80028000), c880t⟩
theorem c880tlll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlll.values = true := by
  decide +kernel
theorem c880tllr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tllr.values = true := by
  decide +kernel
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804501540568) c880tlll c880tllr (by decide +kernel) c880tlll_closed c880tllr_closed
theorem c880tlrl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlrl.values = true := by
  decide +kernel
theorem c880tlrr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlrr.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4307733306793) c880tlrl c880tlrr (by decide +kernel) c880tlrl_closed c880tlrr_closed
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695053412) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880trll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trll.values = true := by
  decide +kernel
theorem c880trlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trlr.values = true := by
  decide +kernel
theorem c880trl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3756754208418) c880trll c880trlr (by decide +kernel) c880trll_closed c880trlr_closed
theorem c880trrl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trrl.values = true := by
  decide +kernel
theorem c880trrr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trrr.values = true := by
  decide +kernel
theorem c880trr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1511172294006) c880trrl c880trrr (by decide +kernel) c880trrl_closed c880trrr_closed
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4377914317266) c880trl c880trr (by decide +kernel) c880trl_closed c880trr_closed
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4306510035509) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 7691413397
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cc3c03330cccc03f300f0c33c30000c03030cc0c00330
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc003c730cccf33333cccf033330cccfc33ff0cc0333f0c
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf32303c8c032330c8c33233334c3cd00334c0cd03334cfcd
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303cc30f0f038330e30fc8cff20c0383f0e
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 14091413397
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1cc033330c003c43330000c3303000cc33330
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3f0c038330e300fcc0f203334cccd300c8ccf2
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 15371413397
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c3cc33300cfc030330c00cc03330000c33030fc0c33330
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f1033c4c0cdcccc4f331cc0c7f0310ccc7f331
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf2ff3c8f0f2fc3c8ccf23c0cbf03203334cccd300c8c0f2
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc3c3fcf0fcfc3ffc0fc0c3f0cc38c03f3c0fccc3f
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 20491413397
noncomputable def c884tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0cc3c00f300fcc33f3000cc03330000c33030cf0c33330
noncomputable def c884tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cccff333f0ccc3333ccccc0333c0ccf3c333f0cffc3330c
noncomputable def c884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c884tll c884tlr
noncomputable def c884trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33233cc8cfcd300c8cc323333403cd033c4c0cd03334c3cd
noncomputable def c884trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f33cfc3f0e300fccc3f0c0383c0e333c8c3f233fc8330e
noncomputable def c884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c884trl c884trr
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c884t⟩
theorem c884tll_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tll.values = true := by
  decide +kernel
theorem c884tlr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tlr.values = true := by
  decide +kernel
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c884tll c884tlr (by decide +kernel) c884tll_closed c884tlr_closed
theorem c884trl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884trl.values = true := by
  decide +kernel
theorem c884trr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884trr.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c884trl c884trr (by decide +kernel) c884trl_closed c884trr_closed
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 23051413397
noncomputable def c885tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c885tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc33cf00cfc330f00fcc33f300c3c03cf0
noncomputable def c885tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c885tlll c885tllr
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33400f1033c733cccc3333ccccff333f0cccc30f30ccf0333ff0cc030f00c3f030ff0c
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c8cf32303c8c332330c8033203cc8c03233f34003230f340ccd3333403cd03f340c32
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfc3c3f30cfc303f00338c03f330fc330e030383c0e000383cf230fc8cff20c0383f0e
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c885t⟩
theorem c885tlll_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tlll.values = true := by
  decide +kernel
theorem c885tllr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tllr.values = true := by
  decide +kernel
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c885tlll c885tllr (by decide +kernel) c885tlll_closed c885tllr_closed
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 75413497
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303c00cf0c03c3ccc3f330f00f003300ccc3c030000c0c030cc0c33330
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cdcc3c4f0f1fc3c7f33c003c7333cf0cf0333c3ccf030f1
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c8300e300cbc032303cb3ccd3f337cccd03334cccd0f337fccd
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30ffcc3fc30c3cc3cf30c30c3cc30f3003fc038330e3c00cf0c3
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 139413497
noncomputable def c887tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b2e052bb400562baebcc64d2002bb41934814aed000018dc0600002abaedb000000000600ac380001800000edc06000028078db0
noncomputable def c887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560003c1d9a68000143400075db81500003c6e05400000032812b2ea52bb40ac9abae4ec2b2601e13b00006e03281
noncomputable def c887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732123078352) c887tll c887tlr
noncomputable def c887trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56000038265e805295d669a294a57565e8a5295d597a000a5752b26a575c94056295d75d9a6800295d669a014a575
noncomputable def c887trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19348003a632b2e05768ed934a95da3b2b2ea5768ec0560f1b9c2000aedc1838002e37060e0159d76e709934815da3b
noncomputable def c887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c887trl c887trr
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741285943077) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x295d02ba3c6faed8078c6e0edc15d7294a029400280018000), (unpackWindows 6 3 5 0xacb95930158c9a40028000), c887t⟩
theorem c887tll_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tll.values = true := by
  decide +kernel
theorem c887tlr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tlr.values = true := by
  decide +kernel
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732123078352) c887tll c887tlr (by decide +kernel) c887tll_closed c887tlr_closed
theorem c887trl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887trl.values = true := by
  decide +kernel
theorem c887trr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887trr.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c887trl c887trr (by decide +kernel) c887trl_closed c887trr_closed
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741285943077) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 203413497
noncomputable def c888tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c03030cc0c30330
noncomputable def c888tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf3033c30cf3303c3ccc3f3300c0f0033c
noncomputable def c888tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c888tlll c888tllr
noncomputable def c888tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c40cf1c33c400f1cccf0f33cfccf300f1
noncomputable def c888tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337fcf10f3c73cf13f3c400cd
noncomputable def c888tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c888tlrl c888tlrr
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c888tll c888tlr
noncomputable def c888trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c8fccdff3343ccdc3334cccdf33373ccd
noncomputable def c888trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccf2f33cbc0f2f00cb00f2303cb0cf2
noncomputable def c888trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c888trll c888trlr
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30f3cc33f30ff0c3cc30cf0c30f30cf0033cc3bf30e0cc38300e30c3bc30eccc3830c3
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c888t⟩
theorem c888tlll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlll.values = true := by
  decide +kernel
theorem c888tllr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tllr.values = true := by
  decide +kernel
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c888tlll c888tllr (by decide +kernel) c888tlll_closed c888tllr_closed
theorem c888tlrl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlrl.values = true := by
  decide +kernel
theorem c888tlrr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlrr.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c888tlrl c888tlrr (by decide +kernel) c888tlrl_closed c888tlrr_closed
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trll.values = true := by
  decide +kernel
theorem c888trlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trlr.values = true := by
  decide +kernel
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c888trll c888trlr (by decide +kernel) c888trll_closed c888trlr_closed
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 395413497
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7303c0ccf3333c0ccc33330000c3303000cc0303c
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30c330e3c00cf0c3303c8ccf203334cccd300c8300e
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 459413497
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550003b1d00012665c540000ed97150000000ca04aa8ca4c4e42aa201d939000065c328101543932b10002ca4cca8000a01db2a0000332e18000000000600aa3800018000016cb86000554a4cac4
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1514800395b5453294a4ccaaaca529335452394a4cc0550ed98ba2aaa01ca4ccaaa8e52933000b6cb9438002800050e000accb94380554a526552aa329498940550e5265501540000e0805549998ba
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732426610213) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3b664cc807694a439480395b2e665d29300018000), (unpackWindows 4 3 5 0x2aa202a80028000), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732426610213) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 523413497
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd03337333c003c40cf10ccc33330000c3303000cc3303c
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30f330e3c00cf0c30c03b300e300c8c0f2333c8330e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 715413497
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd003c40cf13ccf0333ccccf3f33ccc0f03330cccc3f030000c3303000cc3f03c
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf33c3ccf033fc0cff0f30c038c0f2333c8cccdfc3340ccd300c8330e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 779413497
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0f33c3c3f0f3f03ccc0f0f03c0f0f3f330cccc0f33000cc00030cc0c3f0300ccc0303c
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30334f30dfcc34f00d033c7fcf1fc03400f1fccf3f031cccf0c33cf0cf0333c3ccf3f0f1
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cbc0f2333cbf032300cbc032303c8fccd0f3373ccd33334f0cdfc3340ccdf3337fccd
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3fc3cf30f33c3cc3cf3fcccff0333cccff30efc038330e3c0cc30f3
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 843413497
noncomputable def c894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf3c33cfccc3303c00cf03330cccc3f030000c3303000cc0f330
noncomputable def c894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33337cccd3c337f0cd033340cf130337f33ccccf0f33c003c7c0cd
noncomputable def c894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c894tll c894tlr
noncomputable def c894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038f00ef03c8ccf2f33cbc032fc0cbfccdcf334fccd300c8c0f2
noncomputable def c894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3fc3cc3cf3cf3cc30f3cc3cff30e0cc38f30e3c0ccf0f3
noncomputable def c894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c894trl c894trr
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c894t⟩
theorem c894tll_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tll.values = true := by
  decide +kernel
theorem c894tlr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tlr.values = true := by
  decide +kernel
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c894tll c894tlr (by decide +kernel) c894tll_closed c894tlr_closed
theorem c894trl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trl.values = true := by
  decide +kernel
theorem c894trr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trr.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c894trl c894trr (by decide +kernel) c894trl_closed c894trr_closed
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 1099413497
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550003b1d00013665c540000ed97150000000ca04aa8ce6c4e42aa201d939000065c3281015439b2b10002ce6cca8000a01db2a0000332e18000000000600aa3800018000016cb86000554e6cac4
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x151480039db545339ce6ccaaace739b3545239ce6cc0550ed98ba2aaa01ce6ccaaa8e739b3000b6cb9438002800050e000accb94380554e736552aa339cd8940550e7365501540000e080554d998ba
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732426614309) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3b666cc80769ce639cc039db2e665d39b00018000), (unpackWindows 4 3 5 0x2aa202a80028000), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732426614309) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 1163413497
noncomputable def c896tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c896tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7333c3ccf3f33c30cf3c33ccc0f0033cc0cf0333c
noncomputable def c896tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c896tlll c896tllr
noncomputable def c896tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0334fcf1ff3c400cdf33c43cf1033c70cf1333c73cf1
noncomputable def c896tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcb3ccd3f337fccd33337cccdf03340ccdc33343ccd
noncomputable def c896tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c896tlrl c896tlrr
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c896tll c896tlr
noncomputable def c896trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e0c03bccf20003b000ef03c80cf2300c800f2303c8ccf2
noncomputable def c896trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33b00ce3033bc0ce3cc3bf30ec0c38330eccc3800ce
noncomputable def c896trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c896trll c896trlr
noncomputable def c896trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf38c3cef0f3833cef333803ce0333b0cce3333b03ce
noncomputable def c896trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3cc3ccf0f3fcf38f0330c3cff0f3
noncomputable def c896trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c896trrl c896trrr
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c896t⟩
theorem c896tlll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlll.values = true := by
  decide +kernel
theorem c896tllr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tllr.values = true := by
  decide +kernel
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c896tlll c896tllr (by decide +kernel) c896tlll_closed c896tllr_closed
theorem c896tlrl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlrl.values = true := by
  decide +kernel
theorem c896tlrr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlrr.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c896tlrl c896tlrr (by decide +kernel) c896tlrl_closed c896tlrr_closed
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trll.values = true := by
  decide +kernel
theorem c896trlr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trlr.values = true := by
  decide +kernel
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c896trll c896trlr (by decide +kernel) c896trll_closed c896trlr_closed
theorem c896trrl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trrl.values = true := by
  decide +kernel
theorem c896trrr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trrr.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c896trrl c896trrr (by decide +kernel) c896trrl_closed c896trrr_closed
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 3851413597
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa32801caec00028072ba82aa801caec32aa0072bb000012bb86032a8800048c00000000600aa38000180a30e00006028c8800048c
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5518395f3440550e57cd15654395f3459950e57cd10154000e475546000391d0000000ca040005dc32810000395dc55946000391d
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732426609884) c897tll c897tlr
noncomputable def c897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5654000e32a8ca00006262aa801c98980550e578ba000a0001438002caee50e01540000e09546000038265180000e0b2aa0000626
noncomputable def c897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550e49a476654002691d5460009a476518002691e8cc807255e5518000e328aac807255ecab201c95795950009a47
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1757983815882) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736792440017) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe5700e52bb80018000), (unpackWindows 13 3 5 0x5199cab255668ca65542aa8ca31546332a565402a80028000), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732426609884) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trl.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trr.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1757983815882) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736792440017) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 7691413597
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7333c003c43330000c3303000cc3303c
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333c330e3033cccf203334c032303c8300e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 14091413597
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7333c003c43330000c3303000cc3303c
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fc330e303fcccf203334c032303c8300e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 16651413597
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337333c003c40cf10ccc33330000c3303000cc3303c
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fc330eccc38c0ff333c8300e33334c032303cb300e
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 20491413597
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1ccff33ffccc3f3333ccfcf33cfc0ffc00f300cfc00330000c330300ccc3303c
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff0fc38300e0cc38c0ff30fc8c0f2333c80fcd303340ccd300c8cff2
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 21771413597
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x359d0072bb02aa201c93700028072ba82e7401caec339d0072bb000012bb86032a8800048c00000000600aa38000180d30e00006034c8800048c
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339d0135cb1d67404d72c759c8135ca9000b24d72a4b9d0135cb1ce98000e474b9c8135ca90001770ca040000e577150154000e47739c8135ca9
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c902tll c902tlr
noncomputable def c902trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x359d00006262e7401c9898002800050e000b2bb943b39d0000626ceb2395f3a405500003822e72395f3a739c8e57ce9d672395f3a73a60000382
noncomputable def c902trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33a60009ac701543926b1f39c807255ed67201c957b3950009ac7ceb2002755805c8e49d56ce54000e32b3a600038cace720027558b9c807255e
noncomputable def c902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832052410) c902trl c902trr
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24845319401) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x395c0394aee1c9200240018000), (unpackWindows 13 3 5 0x6b3ace745ceb3aceb39ce725ce405ce74cce5402a80028000), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902trl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902trl.values = true := by
  decide +kernel
theorem c902trr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902trr.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832052410) c902trl c902trr (by decide +kernel) c902trl_closed c902trr_closed
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24845319401) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 23051413597
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc3c3f3303c0ccf3333c00cc03330000c03030cc0c0303c
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0cd033340032003c40cf13f3f033fc0fff000cd
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38000e0c038030e00fc833f2303c80cf2333c80ff2
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcccff00ffc33ff003fcc0ff0333803ce03f380cff
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 75421297
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2303b03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 139421297
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aface739d8abea39ce76005ace739d8abea01ce7615ba80039d8016a01ce76005a8e739d8016b39da70005ada169c0016a39da700ac380001800000000060105380001802e6a000143005ada769c0
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x169da0554828003b1daa9001da0540004ed028100010b420540004e768150000000ca06afaced39d8aa900000a06afac2d39d8abeb69ce76005ac2d39d8016b3b4e7600005a10281
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2da16865000b0b4ed54002ced3b55000b69ced54002ce73b55cd5f39ced57357da73b55000a39ced5405cced0b55aab601ced540028076cb1cd543b43684b9aced07a92e6b39da0f73578e73b55
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x172000eb6b3550000403000b69dab08002ce76ac2cd5f39dab0b357da76ac2000a39dab08002ced0ac2aab601dab08002800060e520a0000e080560000382000b0b42b0b3578e76ac2
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527525492845) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x169da73b0e76b42c01da769c2d3b4e739cc73980739da10b400018000), (unpackWindows 10 3 5 0x2aad80b92e6b9abc05666aaaa90a4140028000), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527525492845) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 203421297
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2303b03203370cd00c8cf2
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 267421297
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000ccf203370cdc0cbcf2
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 395421297
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x139da0540005a7681500013b40a04000000328100016840a040003ed0815016b69ce76005aa1f69c0016b39ce760b9a800050c00000000600ac380001802e6a0021ea005abed39d8
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c8003adacd54000100c002ce76ac2000a0001838002bed0ac2000b69dab08002bed3b55000a87da194002ce73b55000a01db2c405c810fb55000b69ced540560000382
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b21f67da769ce739bed0021e00200018000), (unpackWindows 5 3 5 0xb92e6a02b00028000), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 459421297
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a8ed39d8016b685a70005ace739d8016b69ce760b9a800050c00000000600ac38000180abf6000060005a80769c0
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e6a0021ea40005a768150158000ec7400042d08150000000ca040005a1028100013b40a040004e76815
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24363481560) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcd5e000edb4002c2d3b55000b685a194002da73b552e6a01da0f405c8ed0b55000b39ced540028ed3b55
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcd54000100c002da76ac20172000eb68002c2d0ac2000a000183b3578000da2000a3b42b08002ce76ac2
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085450114) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671575217) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed39dad0b007685a63b4ed39ce7385a03b400018000), (unpackWindows 6 3 5 0x5c9735cd5e02b00028000), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24363481560) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085450114) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671575217) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 523421297
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560003b1d000139da0540005a7681500013b40a04000000328100016840a040005ad0815016b69ce76005aeed69c0016b39ce760b9a800050c00000000600ac38000180cd5e000368005adad39d8
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x172000eb6b3550000403000b39dab08b9a80087aa000b6b42b08002da76ac201580000e0805c8376b55000bbb5a194002da73b552e6a006ecf4002ce73b55000b6b4ed54002800060e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671575217) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x6c1bb6ed6b4ed39dad69da739ce76b400018000), (unpackWindows 5 3 5 0xb92e6a02b00028000), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671575217) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 715421297
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c912M : Machine 4 := unpackMachine4 779421297
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2afada769c0016b39ce762aface769c0abeb685a70005ace769c0016b69da70005a80769c0abea01da700ac380001800000000060125380001802e6a000143005ada169c0
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14928003b1d0158000ec740004e7681500010b42056aa48076815000169da054000000328100016840a0405aced39d8016a3b4e76005ac2d39d8aa920000a040004ed0281
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3357ced3b55000b685a197357c2d3b55cd5e3b4ed54002c2d3b55000b3b4ed54002ce73b55000b69ced54b9ada7683d2e6b6869ea40028076cb101733b42d540028ed3b55
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcd5f3b42bab35500004830172000eb6b3578ed0aeacd5f0b42ba8002ced0ac2000b39dab080028ed0ac201580000e08002800060e000b0b42b08002da76ac2
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1413715329922) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527525862693) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b4e76b42c01da769c2d31da769ce739ced085a03b400018000), (unpackWindows 9 3 5 0xb92e6b9abc05666aaaa92a4940028000), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1413715329922) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527525862693) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 843421297
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a80739d8016a39ce76005ace769c0016b69da702afa80039d82e6a000143005ada169c00000000060149380001802b0e000060005a8e769c0
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa48003b1d0158000ec7400042d0815000139da0540005a768150000000ca040005a10281016b69ce76005ac2d39d8016b3b4e7600004ed0281
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced3b55000b685a194002ce73b55000b69ced54002c2d3b5501733b42d573578073b552e6a3b69ea40028076cb12e6a39da0f40028e73b55
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd54000120c002da76ac20172000eb6b3578076aea000b3b42b080028e76ac201580000e08002800060e000b0b42b08002ce76ac2
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2930375656322) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527510813989) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x169da73b0e76b42c01da769c2d3b4e739cc73980739da10b400018000), (unpackWindows 8 3 5 0x1725cd735780accd5555240028000), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2930375656322) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527510813989) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 907421297
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f033331
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf2c33703233c8c0e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1035421297
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x139da0540005a7681500013b40a04000000328100016840a040003ed0815016b69ce76005aa5f69c0016b39ce760b9a800050c00000000600ac380001802e6a0025ea005abed39d8
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c8003adacd54000120c002ce76ac2000a0001838002bed0ac2000b69dab08002bed3b55000a97da194002ce73b55000a01db2c405c812fb55000b69ced540560000382
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b25f67da769ce739bed0025e00240018000), (unpackWindows 5 3 5 0xb92e6a02b00028000), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1099421297
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f033331
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c8c0ef03b032f3c40cdc334cf2
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 1163421297
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 7691421397
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f300c8f0f20c0383331003c4300c000c33030fc030c0cd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 75421497
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0f033100c303030c3331
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3c8c0ef03b032f3c40cdc334cf2
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 139421497
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a39ce76005ace739d8016b69da7017ba80039d8016a01ce76005ac1d69c0016a39da700ac380001800000000060105380001802e6a000163005ace769c0
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a768155a0a000ec740003ad0815aad001da0540004e768150000000ca040005a10281016aeb4e76005aced39d8aad00000a040004ed0281
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced3b55000b075a194002ce73b55000b69ced54002bad3b550173683ad56abd8073b55cd563b43684b9aced072d000a01db2c40028e73b55
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c8003adacd56000100c0028e76ac2000b39dab08002da76ac2000aeb42b08002ced0ac25a0a0000e080560000382000a000183aabd8076ac2
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527659710573) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb4ed39d873b41d600ed3b4dd69da739ce639cc039ced075a168380018000), (unpackWindows 9 3 5 0x557b01725cd405666abaad0b4140028000), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527659710573) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 203421497
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2303b03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 267421497
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0f3331
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fcf2c33703233c8c0e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 395421497
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3c00c0c3030f0331
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2303b032c3c40cdc334cf2
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 459421497
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc034f00d003c40c310ccc4000dfc0f0f3f03ffc0f030000c330303c3c00031
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300efc00c3f320c0c833323c3c833cd0ff34c0cd00c340f0d0c334c032
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x3f3c3300), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 523421497
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f0f3331
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef038cf203370cdc0cbcf2
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 715421497
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560003b1d000139da0540005a7681500013b40a04000000328100016840a040003ad0815016b69ce76005ae9d69c0016b39ce762ab4800018000000000600ac380001802e6a000163005abad39d8
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x172000eb6b3558000483000b39dab08002800060e000aeb42b08002da76ac2000ba75a194002da73b55000aeb4ed5405c8f4eb552e6a01e9cb40028076cb1000b39ced540560000382
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527644560677) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ead3b4e76d3aceb4ed39ce7375a03d380018000), (unpackWindows 6 3 5 0x5c973501599aac0028000), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527644560677) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 779421497
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a8ed39d8016ba75a70005ace739d8016b69ce760b9a800058c0000000060125380001802b0e000060005a80769c0
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16928003b1daad201da0540004e76815000169da0540004ed0281aad20000a04000000328100016840a040003ad0815
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24355092952) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e9d6865000b69ced540028ed3b55000aeb4ed5405cc34eb55cd563b43494b9ada1a72d000a01db2c4002ce73b55
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcd56000120c002da76ac20172000eb68002bad0ac201580000e08002800060e000a3b42b08002ce76ac2
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283394) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d0d5a769ceda75803b3ad31da769ce739bad01da10d380018000), (unpackWindows 8 3 5 0x1725cd405666abaad2b4940028000), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24355092952) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283394) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 843421497
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x158000ec740005a76815aad2000ec740003ad081500016840a040004ed0281000139da05405abad39d8016b39ce76005ada739d82e6a000163000000001805a4e0000600ac38000180016ba75a7000000003281
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33558000483000b69dab0805c8003ada000aeb42b080560000382000a0001838002ce76ac2000ba75a194002da73b55000aeb4ed5405cdb4eb552e6a3b69cb40028076cb1000b39ced56ab48000382
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527645031717) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db569da73b69d600eceb4ed39ce7375a16d380018000), (unpackWindows 7 3 5 0x2e4b9a80accd5755a40028000), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527645031717) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 907421497
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 1099421497
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x169da0540560003b1d0000eb420540005a1028100013b40a040004e76815016aeb4e76005ace739d8016b69ce760b9a800058c00000000600ac38000180016a975a7000000003281
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c8003adacd56000120c002ce76ac2000a0001838002bad0ac2000b69dab08002bad3b55000a975a194002ce73b55000a01db2c405c812eb55000b69ced540560000382
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797387560749) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b25d675a769ce739bad0025c00240018000), (unpackWindows 5 3 5 0xb92e6a02b00028000), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797387560749) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1163421497
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337f3103c70f10cc733100c0c30f0f0f31
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333038ccef33bcf200cb03233cb00e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 1291429297
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf3700f1303c4c0cd3c3c030cc000c30030cc0c000f1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c0f0ec3c38cf0ec0fc8300e0cccb333200fcb300e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 3851429297
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33033cccffc0f3f00ffc0fff00cfc330f03c3c33030000c030300c3c333f0
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcd0ff340fcd30f3433cdc3f34c0cd00f3400cd003c700f1c033703cd
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2000383f32c3cc8cf3200fc8c3320ccc80332c00c8c032c0cc80f32
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc00f03f3b0fce3033f00ce00f3b0f0e0c0380f0e0033b03ce
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 7691429297
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c33cf0cc3c33f300c3c0f0f0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd303343fcc0f33033cc003c73ff03ffc0f3f00cfc333f00ffc030cc
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc8cf3230cc8cc3200cc833320ff340fcd33f34c3cd3333403cd0cf34c032
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf30c3ccf0f3333c0f0e3003c300e00fc80ff20f038cc0f
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 14091429297
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e300fc03f2300c833320c03800f130334f0f0000c330300c33033cd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 20491429297
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033403cd0cf303fcc003c433f00ffc030f0000c330303c3c030cc
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03c38c03f303fc03f203fc8333203f34c03203cc8300e
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21771429297
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cb33cd3cf37c0cdcc3c4c0cd0cf3700f1cc33000f1fc3c00030cc0c0f0f00c33030f1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f0fc3b3f0e33c380f0ec3c3bcf0e0c03b03f230fc8f3320cccb333200fc8f00e
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 7691429397
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff0f0c0f3000c303030c0cf0
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccd33c7cf13f300f1c3c40cd
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbf3203cb0f20ccb3323f37fcdc0c8f32
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30fcc38f0e303bc0e0c3bf0e
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 20491429397
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc3f30c0c3fc3ff03c330f033c0f3000c0c3003c3cf0
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8fcd0f373cdff37ff103373f1c3c43f13fc70cd
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c939tll c939tlr
noncomputable def c939trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e3c38c0e003b00e0c3b0f20fcbf32ccc8f3203cb3f2
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fff3803fc0fc3cecf38cce033b0cef338fce
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trl.values = true := by
  decide +kernel
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 1291429497
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f10c3f330fc003c4f0f0000c3c030cc0c3f0f0
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0323cf37f3cd300c833cdfc3c4c0cdf033733cd
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e30fcbc3f20c03803f2cccc8f332fcccb03f2
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03cff0effc383f0ec3c38cf0ef3c3b3f0e
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 3851429497
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34c0320cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc38f00ff3c3b0f0e33c383f0e0c03b03f230fc8f3320cccb333200fc80f0e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 8971429497
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f033f00ffc030f0000c03030cc0c0f0f0
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400cd30334330d0fff000f10c0343f0d
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c942tll c942tlr
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf0cf3cf3c0f0e0c0380c0e3c03c0ff203cc803f200cc80fcd000c8c0320ccc8000e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 10251429497
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e3c03c03f2300c833320c03800f130334f0f0000c330300c3f033cd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 20491429497
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e3c0fc03f2300c833320c03800f130334f0f0000c330300c3f033cd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 23051429497
noncomputable def c945tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffc0c3f033fccffc0f3f00ffc0fff00cfc330f03c3c33030000c030300c3c333f0
noncomputable def c945tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc032000cb003233f340fcdc3f343fcd30f3403cdc0f3700cdc03c400cd3033433cd
noncomputable def c945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c945tll c945tlr
noncomputable def c945trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0e0c0380f0ec00380ff200038c00e0fccb0f3233cc83332c0cc8c33203cc803f2
noncomputable def c945trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff0ff3b0fce33f38f03f0cf3b03ce30f3830cec0338c0ce00f380fce
noncomputable def c945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c945trl c945trr
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c945t⟩
theorem c945tll_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tll.values = true := by
  decide +kernel
theorem c945tlr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tlr.values = true := by
  decide +kernel
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c945tll c945tlr (by decide +kernel) c945tll_closed c945tlr_closed
theorem c945trl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945trl.values = true := by
  decide +kernel
theorem c945trr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945trr.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c945trl c945trr (by decide +kernel) c945trl_closed c945trr_closed
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 7691429597
noncomputable def c946tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030f0cf0f3c0ff0ccc0f3000c0c300cc3f30
noncomputable def c946tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3c4cf133f0ffc03c7cf1
noncomputable def c946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c946tll c946tlr
noncomputable def c946trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8f32fcc80f2c0c8332cf34fcdff37332
noncomputable def c946trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcc38f0e303bc0e0c3bf0e
noncomputable def c946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c946trl c946trr
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tll_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tll.values = true := by
  decide +kernel
theorem c946tlr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tlr.values = true := by
  decide +kernel
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c946tll c946tlr (by decide +kernel) c946tll_closed c946tlr_closed
theorem c946trl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946trl.values = true := by
  decide +kernel
theorem c946trr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946trr.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c946trl c946trr (by decide +kernel) c946trl_closed c946trr_closed
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 20491429597
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4cfcffc0c3c3ff03f0cfc0cf000c0c30f3c0ff0
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323f37fcd00cb0cd0f37ff1cfc4ff103373cd
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc38f0ec038c0e0c383f2cfc80f23ccbf32c3c800e
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffff380ffc3fc3cecf38cce033b0cef338fce
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 75437217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103343f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cce00cb032c03bcce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 139437217
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0323038303c3c40cd00c0c3003c70cd
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 203437237
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c4c0c00c303030c00f1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc0ec0c80f2c3cbc0e
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 203437277
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330380f2c3c8303c3370f10334c0c00c0c3003c7032
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 203437297
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0cc0e03cb0f2c00c03203370cd03c403030c0c0cc3c7032
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 203437337
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c300e00c0c00f230334c032303c800f10c033300c0003000300c0c330303003000cd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 203437357
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 203437377
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340f100c0c3030330f1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f00e03cb0f20038c0e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 203437497
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c0e0c0f03203370cd03c403030c0c3cc3c40f2
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 203437537
noncomputable def c957tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ced000bacc000155d7a8005d000bacc63b4002eb30ba9800058c00000000600ac38000180738e0000601da9800058c
noncomputable def c957tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0408981755f4022755d57d18e70175ee8000a05d7ba0ac70175ee8cb1c05d7ba1ce70175ee8
noncomputable def c957tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1122679500) c957tlll c957tllr
noncomputable def c957tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b1cbaf72e59962ebdcb97658baf72e5ce70003b1d0000baf60540560003b1d639c000ec740562ebdcb9
noncomputable def c957tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb1c0001cb8002800060e2b1c0001cb98e70000382639cbaf72e5ce72ebdcb901580000e09ce70000382
noncomputable def c957tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3489441504441) c957tlrl c957tlrr
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49009281) c957tll c957tlr
noncomputable def c957trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1996000b756739d55d5cb80042ebd9c20158002dd58ac7557572e2b1c05d5cbb2c7017572e739c05d5cbb2c7557572e
noncomputable def c957trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x174000e7698e72eab756739cbaadd599962eab756639c002dd59ce7000b7560158baadd59d962eab756
noncomputable def c957trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033130190678) c957trll c957trlr
noncomputable def c957trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b3355d59d9cec8175676000b55d59db2cc817567673b4000e76800281756762b3205d59d98ec8175676
noncomputable def c957trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x739c01db4ef2c70076d3b639c01db4ec0028076d3363b355d59d9cecd57567600015ec100cac70076d3b
noncomputable def c957trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490958497398) c957trrl c957trrr
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1712886659546) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153940782) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xbaf6aba81755d56002c0018000), (unpackWindows 17 3 5 0x39da63b402e9cecb1d9cb325665ce731cecb1c5639d96332c015800200028000), c957t⟩
theorem c957tlll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlll.values = true := by
  decide +kernel
theorem c957tllr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tllr.values = true := by
  decide +kernel
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1122679500) c957tlll c957tllr (by decide +kernel) c957tlll_closed c957tllr_closed
theorem c957tlrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrl.values = true := by
  decide +kernel
theorem c957tlrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrr.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3489441504441) c957tlrl c957tlrr (by decide +kernel) c957tlrl_closed c957tlrr_closed
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49009281) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trll.values = true := by
  decide +kernel
theorem c957trlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trlr.values = true := by
  decide +kernel
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033130190678) c957trll c957trlr (by decide +kernel) c957trll_closed c957trlr_closed
theorem c957trrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrl.values = true := by
  decide +kernel
theorem c957trrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrr.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490958497398) c957trrl c957trrr (by decide +kernel) c957trrl_closed c957trrr_closed
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1712886659546) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153940782) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 203437557
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330380f2c3c8303c3370f10334c3c00c0c3003c7032
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 203437577
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c3030f30f1
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c0cec3c800e303b0ce
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1547437217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c3c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 2827437217
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334ccd00c40f100c0c30f0c30f1
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc30c00f0c3cf033038303cc0c0c3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 4107437217
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf0300c80cdc3340f100c0c30c3c7032
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 7947437217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c303030c30f1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303303bc0e0c0cf03
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 10507437217
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf0300c80cdc3340f100c0c30c3c7032
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 14347437217
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c3c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 15627437217
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdf3c40cd33340f1c3c7c3000c0c3030c4cf1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c303303bc0ecc0c0c3
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 20747437217
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdcfc4ff1ffc40f1c3c40f000c0c30c3c03f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03f3c0ff03030fcce0c0cc0ec0cb00e333b303
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 22027437217
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c3c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 395437237
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030c330cc0300330000c0c030cc0c30330
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c730f1033c400f1f30303c0ccf03030f1
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c969tll c969tlr
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0c3303ccc0f330e3c038330e3cc3bc0f2f00c8c0f2f03343cf1cf3c4c0cd300c8300e
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 395437277
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c73ff00303333f0cf3c033f00ffc330f0cfcc030f0cf0c00030cc0c00c30cccc03cf0
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c300e03cc8cf320f0380332300c8cc3203f34cccd00f34c3cd33f34c332
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 395437297
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303373ff0cf3c333f0030333330cfcc00c30000c33030cf0c330f0
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f03803030cc0cc33233cc8c03230f34cfcd330c8300e
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 395437337
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c003c73cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0ccf320c0383c0e300c8cc3233334c3cd33f34c332
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 395437377
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303000f1ccfc330f0cf3c33ff0cccc03c30cf0c33030000c03030030c33f30
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f030f038cf320c0380303330c80032300c8c3cd30334cccd33f34c332
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 395437397
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0cdccfc33ff0030333f30cc3c33c30000c33030cccc33cf0
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c300e0f0380003330c8c33230f34cfcd300c8cf32
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c990M : Machine 4 := unpackMachine4 4427437217
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c0cd333373ff00cfc333f00ffc000f1
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c990tll c990tlr
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0f030fc0c0c030f03800030cc0ccf3230cc80f32330c80fcd33f34c03200cc8300e
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 8267437217
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303373cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303c300e0f0383303330c8c33230f34cfcd300c8cf32
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 9547437217
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c0f330cfcc0ff30cf0c0fc30000c330303c0c33330
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340031030c400f13cfc33ff0cf3c0fcf0ccfc0fff0
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c8c0320c0c8cc320cf34cfcd333343ccd30f343fcd
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f030303c030f0c0383c0e0ccc8cf320fcc83303
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 10827437217
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccd00334c0cdcffc33cf0ccfc000f1cfcc33c30cccc33030000c030300f0c330f0
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c0c0f00c0c00030300c33030c038c33233cc8c03233f340032330c83c0e
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 21067437217
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116ab5d36b845ab374dae116aba6d6b845aad6b5ae116acdad6b845aa374dae116a80036b845aa01b5ae00003a0b18000000000600a8380001800001082c60116a8dad6b8
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8b3a6d7552a2c374dd54a8b35ad7552a2c01b5d54a8b0dad7552a2d36b5d5400000032810001058ca0516acdae9c045aa36ba70116ab5ae9c045aae9ba700054000371d
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196819933632) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8b35aeac22a2d36bab08a8b006eac201513742cb80543a10b2e2a2c36bab08002c20b40e01503742cb8002800040e2a2d374dd540540000382000ae82d03805435d0b2e
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15136ba16c0543a6e85b000b374208c0540dae85b0150d6ba16c0003a10597000a01ba08ca8b4dd0ac22a2c3742b08a8b35d0ac20000374165c002b5d0823
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724568566466) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724563736405) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x4dd36ba6374dd084dd06ba03741d374dae6b5c36b80373a6d9b5ad6b46d6806d8416e82c0018000), (unpackWindows 4 3 5 0x2a2c02a00028000), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196819933632) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724568566466) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724563736405) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 22347437217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303373cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03030fc300e0f0383303330c8c33230f34cfcd300c8cf32
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 1995437217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf370cd0f373f1c3c43f10337ff00fc0ff033c003030c00f0f3c00f1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cf330c3c333cf38fcecccccce033b0cec038032c0c800e30383ce
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 3275437217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x32cf34fcdc3343f103343cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fccccfce0cccf330f3b0ce3338c0e003b00e033b3ce
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 8395437217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc000f1ccfc0f3f0cffc33f303c3c00c30000c33030cf0c0fcf0
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0ccccc032330c8cfcd3333433cd0ff34cf32
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 9675437217
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0c0383333300c833cd0ff343f32003c4fff0030c4f0f0000c330303cfc0c0cd
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 10955437217
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf130334fcf00cfc03ff00c3c0f0f0000c330300fcc03cf0
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03330cccc0f33300c80c3200f3433cd03f34300e
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16075437217
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cf34fcdff370cd3fc7ff103343cd
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cec33bcce0f3bc0e003b00e30380ce
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 779437217
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f03b03230383330334cf1f3c40f100c0c30c3c70cd
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 843437237
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c0c00c303030c00f1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ec0c8cf2f3cbc0e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 843437277
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf333038cf2f3c8333c3370f10337c0c00c0c3003c7032
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 843437337
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038333330334c0323c3c8f00cfc030000c000c330300c03000f1
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 843437377
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc0ef3c8c0e0ccf03203370cd03c403030c3c0cc3c4cf2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 843437537
noncomputable def c1007tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb95267dbb066e20001230000267d794015499f6ec00004faf18000000000600aa38000180630e0000600bb8800048c
noncomputable def c1007tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18cd80099c4631899f6ec005d80099c4533600267132a6267dbb0665499f6ec3395267dbb02a9899f6ec14c6267dbb0
noncomputable def c1007tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483146255280) c1007tlll c1007tllr
noncomputable def c1007tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c60003a1d0001d78ca040550003a1d5318000e8758c60133eec2a9804cfbb32a60133eec531804cfbb00000003281
noncomputable def c1007tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339ccfb7ca92e733edf2a559ccfb7ca966733edf2a54cccfb7ca901733edf2a4aaccfb7ca9cab33edf2a58cccfb7ca9
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754678953) c1007tlrl c1007tlrr
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672349932) c1007tll c1007tlr
noncomputable def c1007trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382ca993edf2c54c64fb7cb163193edf2c73954fb7cb12e553edf2c55954fb7cb166553edf2c4aa64fb7cb1
noncomputable def c1007trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14cd80038d2ca9800259394c6000964e0176000e3498c60000626000a0001438002cfaf50e53180001898055267d63e
noncomputable def c1007trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702417662850) c1007trll c1007trlr
noncomputable def c1007trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339ca67d55e2e7299f557959ca67d55e667299f55794cca67d55e017299f5578aaca67d55ecab299f55798cca67d55e
noncomputable def c1007trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c60074db32a9801d36cf2a60074db3531801d36ccaa60133676565404cd9d99950133676ce5404cd9d80028074dab
noncomputable def c1007trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795912386166) c1007trrl c1007trrr
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1704430942418) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22900604081) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x133e81339f5e00240018000), (unpackWindows 23 3 5 0xc66d4cd80bbce72cce559c97396332a6672ac95590172c6314c6654c2a999ca99952b2a2e5402a80028000), c1007t⟩
theorem c1007tlll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlll.values = true := by
  decide +kernel
theorem c1007tllr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tllr.values = true := by
  decide +kernel
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483146255280) c1007tlll c1007tllr (by decide +kernel) c1007tlll_closed c1007tllr_closed
theorem c1007tlrl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlrl.values = true := by
  decide +kernel
theorem c1007tlrr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlrr.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754678953) c1007tlrl c1007tlrr (by decide +kernel) c1007tlrl_closed c1007tlrr_closed
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672349932) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trll.values = true := by
  decide +kernel
theorem c1007trlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trlr.values = true := by
  decide +kernel
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702417662850) c1007trll c1007trlr (by decide +kernel) c1007trll_closed c1007trlr_closed
theorem c1007trrl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trrl.values = true := by
  decide +kernel
theorem c1007trrr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trrr.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795912386166) c1007trrl c1007trrr (by decide +kernel) c1007trrl_closed c1007trrr_closed
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1704430942418) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22900604081) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 843437577
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c30f0f30f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccccef3cb00e303bcce
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 2187437217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c303030c30f1
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 3467437217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c334ccdf3340f1c3c7c3000c0c30c0c40cd
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffccccf30ccf3333ccfcf3
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 4747437217
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 9867437217
noncomputable def c1012tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4fff0000c4f0f0000c330303c0c0f3f0
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3430cd0cf37f00d00034300d3c034c0cd
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1012tll c1012tlr
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3ff00f00c3c300f3c3cc000f3c03ff0330c0ccf0330c03830320ccc83f32000cc3333
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x3f3c3300), c1012t⟩
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tll.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlr.values = true := by
  decide +kernel
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 11147437217
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fcccc0ec337032c3c403030c00f10337c0e
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 16267437217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdf3c40cd33340f1c3c7c3000c0c30f0c4cf1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc333303bc0ecccccf3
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
noncomputable def c1015M : Machine 4 := unpackMachine4 23947437217
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec334032c0cb0f100c0c3003c40cd
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333333bcce0cccf33
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 1035437237
noncomputable def c1016tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x14a9186a175288f0a2a45c00da850347ca9170036a140d0a9183400da85d2800040d0036a174a245d03400da85d2814a9170036a140d000000000da8501400000085d48f0c00a2a45c00000080c5cd2870000000c000000000000003000052870000000c00d28a1c0000003002a45c80000000c0245c83400da85d28
noncomputable def c1016tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xa9174000036a2842a45c80000da8a1000004000036a28414a9170036a121d000108800000d56891742200000355a1f2a45c00da848747df2a485d48f617057ca9217523d85c29f2a485d48f6170014a9217523d85c7ca9186a175288f0a9188836a17554834a2a485d48f617245c88800000d568
noncomputable def c1016tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 732474969129525820) c1016tlll c1016tllr
noncomputable def c1016tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x14a9170000033485834a2800000da1d91734a0000036874834a2800000da1d0000007523c3140400052800000da1d40d28a0000036875f7df2a17523dd9015f7ca85d48f7640a7df2a17523dd900057ca85d48f7640834a2a17523dd9040d28a85d48f7641834a2a17523dd9034a7ca85d48f764000000000000c501
noncomputable def c1016tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1f7df7dd48f75f2915f7df7523dd7ca4a7df7dd48f75f290057df7523dd7ca5034a7dd48f75f2960d29f7523dd7ca4d29f7dd48f75f2900015f7523dd7ca5740d29d48f75f2991834a7523dd7ca5720d29d48f75f297ca9170000033484000015d48f75f2901034a7523dd7ca4834a7dd48f75f29
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 732474580337216801) c1016tlrl c1016tlrr
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90853408497040) c1016tll c1016tlr
noncomputable def c1016trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x50000002839034a2800000070291734a0000001c0800052800000070228a9186a17553625f2a461a85d54d8920d28a0000001c08a91740000354d892a45c80000d53624000040000354d8928a9180da85d48d400004036a1752352a45d00da85d48d452a46036a1752357ca9180da85d48d452a461a85d54d89
noncomputable def c1016trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x245c83400000ca5629f2a40da85d5d29f7ca9036a17574a0052a40da85d5d28a7df29a85d4a43e7df7ca6a175290f857ca9036a17574a34a7ca6a175290f8000529a85d4a43e0057ca6a175290f8a91734000000a0e01034a0000002839740d28000000a0e00000585d48f283857df29a85d4a43e
noncomputable def c1016trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1666563309324732942) c1016trll c1016trlr
noncomputable def c1016trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x28a9176a17523c8d834a2800036a48614a9176a17523c8df7df7e17523ca7615f7df85d48f29d8a7df7e17523ca7691834a0036a129d8015f7e17523ca7640d29f85d48f29d9834a7e17523ca7600015f85d48f29da45d03400000ca562a460d0da85d2958d28a9000000d76a20d29f85d48f29d8d29f7e17523ca76
noncomputable def c1016trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1f7ca91a85d48f6315f2a46a17523d8ca7ca91a85d48f630052a46a17523d8ca2a45da85d48f437ca9176a17523d0cd28a91a85d48f630000006a17523d0e460d2800036a12b2a45cd0000da84ac040d2800036a12b0000050000da84ad720d2800036a12b5d034a0000da84ac52a45da85d48f43
noncomputable def c1016trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2245684169048100643) c1016trrl c1016trrr
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 285048389552726) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 761515170992706101) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0x36a10da85d0000da6a175285d48f000003000000), (unpackWindows 44 4 6 0x7df2a429f2a415f2a434a2a40052a47df7df29f7df15f7df34a7df0057df60d29f40d29f20d29f00015f7ca91828a91814a9187ca91728a91714a9172a45d00000102a460d2a45cd91740d00040d91720d7df7ca29f7ca15f7ca34a7ca0057ca91834a91734a5d034a01034a5c834a60d28a40d28a20d28a00014a2a45c8000005000000), c1016t⟩
theorem c1016tlll_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlll.values = true := by
  decide +kernel
theorem c1016tllr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tllr.values = true := by
  decide +kernel
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 732474969129525820) c1016tlll c1016tllr (by decide +kernel) c1016tlll_closed c1016tllr_closed
theorem c1016tlrl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlrl.values = true := by
  decide +kernel
theorem c1016tlrr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlrr.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 732474580337216801) c1016tlrl c1016tlrr (by decide +kernel) c1016tlrl_closed c1016tlrr_closed
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90853408497040) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trll_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trll.values = true := by
  decide +kernel
theorem c1016trlr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trlr.values = true := by
  decide +kernel
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1666563309324732942) c1016trll c1016trlr (by decide +kernel) c1016trll_closed c1016trlr_closed
theorem c1016trrl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trrl.values = true := by
  decide +kernel
theorem c1016trrr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trrr.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2245684169048100643) c1016trrl c1016trrr (by decide +kernel) c1016trrl_closed c1016trrr_closed
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 285048389552726) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 761515170992706101) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 1035437277
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30e0ccccc032003c8300e0333000f1000c330300c030c0cd
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 1035437337
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x56a261d300053036a2611000000da8521400000f6a14851f3116a260f280000214920c0000006a1483000000000000c0053070000030000001d5090c0000006a149214
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc5010000142431404531160f6a28414c4613da8a10014c60a61d903245da89829d000053da8527c14c4436a13d2053113da84f4814c92260a617053110036a284
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426963601476) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x585248c0e00015a8523038014c000007020001400003038000575424c0e00014a61d7cc457cc8983da4500002148314040000898754150053000036874014c6a13da45
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1613da84cc000061d509030001400da84cc015f60f6a13314c92261d5d4857cc8982916200531a8524528014c0da8514a00530f6a14528015f60a60c76
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1427570500646) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1226884353) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0xf6a20da88f6a10da86261d84f6983da00369a89860a6187546a14a14926a13e260f89829d5090000c0000), (unpackWindows 6 3 6 0x14c90015f15f30014c000140000), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426963601476) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1427570500646) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1226884353) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1019M : Machine 4 := unpackMachine4 1035437377
noncomputable def c1019tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc9170d884a3c3245d562128f2469100000a0c3245c0000283000000d88521491a4400000c0000003d8243000000000000c0053070000030069a4400000c01a69100000a0c
noncomputable def c1019tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc9170d554a5469a4555552950c91700354a5469a443555295246910d554a543245c00032951a69100354a540001d56213d21a6910000ca5491a4400032952469100354a54
noncomputable def c1019tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30291808072) c1019tllll c1019tlllr
noncomputable def c1019tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f3240d885d6869a69562175a2469a0d885d6832468362175a053240d885d6869a4435555581a691555555603245d55552951a6910000d56069a4400d55581a69a0d885d68
noncomputable def c1019tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a7cc0d885d907df3036217640014c0d885d9015f3036217640c7cc0d885d9091a4400d88a1246910d56228432469562175a0532455885d687cc91562175a2469155562284
noncomputable def c1019tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 640578627329384) c1019tllrl c1019tllrr
noncomputable def c1019tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 640539969276500) c1019tlll c1019tllr
noncomputable def c1019tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2469f62175f3115f7d885d7cc4531f62175f317cc7d885d7cc5a69f62175f3100001884f6074000562175f31000000003140400006090c5010053000036074015f62175f31
noncomputable def c1019tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a69a0d55584591a6835556114c91a0000d84569a6800d56116469a003558453247d885d7cc5a69a0000d84569f7d885d7cc5f7df62175f3191f7d885d7cc6469a0000d845
noncomputable def c1019tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219762237333297) c1019tlrll c1019tlrlr
noncomputable def c1019tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a7cc62175f917df31885d7e44014c62175f9115f31885d7e44c7cc62175f9132469885d7da4532462175f6991a6955556115a69a62175f6991a69885d7da5f32462175f69
noncomputable def c1019tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x91a68000344aa469a0000112a32468000044a9a69a0000d12a00014f6093038014c84f624260053000001c080000621487020001400003039a69a0000112a
noncomputable def c1019tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 641893098020753) c1019tlrrl c1019tlrrr
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464656763541573) c1019tlrl c1019tlrr
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 641891679362448) c1019tll c1019tlr
noncomputable def c1019trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc91a0d88512a32469562144a9a69a5555512a91a69555544a8c91a5555512a69a68355544aa469a0d55512a69a6800d544aa469a0035512a3246800d544a8c91a0d55512a
noncomputable def c1019trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2469a55529a4632469554a691a469a0d529a4632468354a6919a69a55529a4691a6800ca6918c91a00329a4691a68000a6918c91a00029a4669a6800ca6919a69a0d529a46
noncomputable def c1019trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464655332055622) c1019trlll c1019trllr
noncomputable def c1019trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x532462129a5e7cc91884a6979f3240d529a5e14c91554a6979f32455529a5e14c9000ca6979f32400329a5e3246956226918532400029a5e7cc90000a697853240d529a5e
noncomputable def c1019trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15f7c362131d9f31f0d884c7669a7c362131da469f0d884c767cc9155555d88015f0d884c7614c91884f5d89f324003557627cc9035555d88531f0d884c76
noncomputable def c1019trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548810921138018) c1019trlrl c1019trlrr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 221113733388870) c1019trll c1019trlr
noncomputable def c1019trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x57df55884c7631f7d562131d9f31f55884c7669a7d562131da469f55884c763247c362131d8015f55884c7669f7c362131d9f7df0d884c7691f7c362131d8531f55884c76
noncomputable def c1019trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc7cc0d56248669f3035589219f7cc0036248691f3000d8921857cc0d56248615f3000d89218c7cc003624867df7d562131da47df55884c763247d562131d9a7cc00362486
noncomputable def c1019trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 466052631252086) c1019trrll c1019trrlr
noncomputable def c1019trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x84f609030001400d884ce469a0036118a91a683558462a469a5556118a69f3155589219f7cc5556248691f303558921857cc5556248631f315558921a47cc55562486
noncomputable def c1019trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x32469555885acc91a0d56216b69a69555885ae469a5556216b7cc9000d885ada69a0d56216b91a6800d885acc91a0036216b14c9000d885ae469a0d56216b
noncomputable def c1019trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464655335432555) c1019trrrl c1019trrrr
noncomputable def c1019trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 553930745848966) c1019trrl c1019trrr
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219760818670710) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 221113506386218) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x156210d88555580d56213d80036155550d55400d56213cf6090000c0000), (unpackWindows 24 3 6 0x7cc9053243247e47df7df7da7df31f7c57df91a7da69f7cc7c531f0057cc91a91a69a69a91f31f7cc69f30c7cc15f30014c000140000), c1019t⟩
theorem c1019tllll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tllll.values = true := by
  decide +kernel
theorem c1019tlllr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlllr.values = true := by
  decide +kernel
theorem c1019tlll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30291808072) c1019tllll c1019tlllr (by decide +kernel) c1019tllll_closed c1019tlllr_closed
theorem c1019tllrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tllrl.values = true := by
  decide +kernel
theorem c1019tllrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tllrr.values = true := by
  decide +kernel
theorem c1019tllr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 640578627329384) c1019tllrl c1019tllrr (by decide +kernel) c1019tllrl_closed c1019tllrr_closed
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 640539969276500) c1019tlll c1019tllr (by decide +kernel) c1019tlll_closed c1019tllr_closed
theorem c1019tlrll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrll.values = true := by
  decide +kernel
theorem c1019tlrlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrlr.values = true := by
  decide +kernel
theorem c1019tlrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219762237333297) c1019tlrll c1019tlrlr (by decide +kernel) c1019tlrll_closed c1019tlrlr_closed
theorem c1019tlrrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrrl.values = true := by
  decide +kernel
theorem c1019tlrrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrrr.values = true := by
  decide +kernel
theorem c1019tlrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 641893098020753) c1019tlrrl c1019tlrrr (by decide +kernel) c1019tlrrl_closed c1019tlrrr_closed
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464656763541573) c1019tlrl c1019tlrr (by decide +kernel) c1019tlrl_closed c1019tlrr_closed
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 641891679362448) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trlll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trlll.values = true := by
  decide +kernel
theorem c1019trllr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trllr.values = true := by
  decide +kernel
theorem c1019trll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464655332055622) c1019trlll c1019trllr (by decide +kernel) c1019trlll_closed c1019trllr_closed
theorem c1019trlrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trlrl.values = true := by
  decide +kernel
theorem c1019trlrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trlrr.values = true := by
  decide +kernel
theorem c1019trlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548810921138018) c1019trlrl c1019trlrr (by decide +kernel) c1019trlrl_closed c1019trlrr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 221113733388870) c1019trll c1019trlr (by decide +kernel) c1019trll_closed c1019trlr_closed
theorem c1019trrll_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrll.values = true := by
  decide +kernel
theorem c1019trrlr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrlr.values = true := by
  decide +kernel
theorem c1019trrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 466052631252086) c1019trrll c1019trrlr (by decide +kernel) c1019trrll_closed c1019trrlr_closed
theorem c1019trrrl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrrl.values = true := by
  decide +kernel
theorem c1019trrrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrrr.values = true := by
  decide +kernel
theorem c1019trrr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464655335432555) c1019trrrl c1019trrrr (by decide +kernel) c1019trrrl_closed c1019trrrr_closed
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 553930745848966) c1019trrl c1019trrr (by decide +kernel) c1019trrl_closed c1019trrr_closed
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219760818670710) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 221113506386218) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 1035437537
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce5404cefc0b950133bf0565404cefc32ae00099c456543a6eec33950e9bbb0533800267100550e9bbb0672200012300000e9b79400014dbc60000000001802a8e00006018c3800018057220001230b950e9bbb0
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32acd377ca901734ddf2a4aacd377ca9ce7299df2a4b9ca677ca9567299df2a4002d377ca92ab299df2a54c60003a1d017299df2a40006de3281ca9804cefc000000032810154000e8772aca677ca9
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731756313584) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32ae00038d25654002593b395000964eca980001898002800050e000b4dbd4380550e9b63e01540000e095952677cb1ce5499df2c40552677cb156734ddf2a739cd377ca92e5499df2c54c60000382
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32a60074db3000a01d36acaa60074db3ce5401d39bb39c8e9b55e2e5401d39b8aa60074e6e2e723a6d57b39c813355e01723a6d578b9c813355e2ab204cd57b2ac813355e567204cd57959c8e9b55e
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429687253202) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798011915433) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3a6c03a0133a6de00240018000), (unpackWindows 17 3 5 0x299ccab99ce559c9739cab2556405ca98cca9855333952b2a2e5402a80028000), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731756313584) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429687253202) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798011915433) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 1035437557
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21eb8f1d7bc87aebc75ef0002af1ddb087aebc75eb21ebbf1d7ac87ae0001ef00000f1d99487ae0001eb00006e8918000000000600ac3800018087ae00016321eb8f1d7ac
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c3c002f174acf63abc5d00018ecca0400063bba150158000f0759ebbf1d5ec0000000ca059eb8f1d5ec000abc77700002bf1ddc067aebc757b00005123281
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2331025463228) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c3c002ef88b0f63abbe2000afc76138acf63bbbd22c3c000ef880567774f26000a3c76138002800060e2c3d8ebf1740560000382000bba25838002af1d84e
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16007e3bec05875f8efb000a01e3acc0580178efb0159d5e3bec05801f8f760161d7e3dd80580178f762c3d8ebef880580078f760161d5e3dd80007774483
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 759940840418) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 759940840541) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x3f1d5e3a3c771ddf5f803f1d5e00bc0078eee98ebc007e3ab0017ba240018000), (unpackWindows 6 3 5 0xb0f159e016002b00028000), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2331025463228) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 759940840418) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 759940840541) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 1035437577
noncomputable def c1022tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36af0e9dcd8b3bc3a773600038e9d6c400003a77360aaf0e9dcd857a60001231de9800048c00000000600aa38000180b38e00006000000e9d894
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550000382f59c0000e09db553b9df9059d4ee77e7d6753b9df9f59c000e87405553b9df900014ee4a040550003a1d059c000e8755b553b9df9
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1022tll c1022tlr
noncomputable def c1022trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36af00039d2b3bc000e74b6af0009b4eb3bc0026d38aaf00039d277ac0001c9800b0e9d736000a000143800053adb1e57ac0001c98aaf0009b4e
noncomputable def c1022trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15eb0074ebb77ac01d3aec1670074f76000a01d3aac00b0074ebb015401d3dd95b50074f762ab63a7559b6ad8e9d566b3b63a75599db50074f76
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686413158) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87757698) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d3a01d00018000), (unpackWindows 16 3 5 0xb3bdb578aaf59dbdab6556ddeb2bd6002deb381673b6a56d402a80028000), c1022t⟩
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tll.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlr.values = true := by
  decide +kernel
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trl.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trr.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686413158) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87757698) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 1099437257
noncomputable def c1023tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5dc92812ea6e6d31723a9b9b4c5c0000000ca04ba98074c5c00000000600aa380001808a8e00006023a98074c5c
noncomputable def c1023tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f0000e34405d5dcda4dc475773693753c0e977450000da5dc540550003a1dc454000e87753c3697745
noncomputable def c1023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15300373) c1023tll c1023tlr
noncomputable def c1023trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4743a5e6ea788d2eed3601743a5e6ea788800050e01540000e0b1150000382000a0001438002d2eed26
noncomputable def c1023trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9e22e6d2fae3a9d2ee6e3000ae6d2fae7888074babc474da5e6e800052ee483000a01d2eacba9d2ee6e3
noncomputable def c1023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25021741498) c1023trl c1023trr
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3658336753873) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6d2e3a5dcda0074a5dd77340018000), (unpackWindows 10 3 5 0x311d00bad4f11d4cba9cf11c45402a80028000), c1023t⟩
theorem c1023tll_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tll.values = true := by
  decide +kernel
theorem c1023tlr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tlr.values = true := by
  decide +kernel
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15300373) c1023tll c1023tlr (by decide +kernel) c1023tll_closed c1023tlr_closed
theorem c1023trl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023trl.values = true := by
  decide +kernel
theorem c1023trr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023trr.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25021741498) c1023trl c1023trr (by decide +kernel) c1023trl_closed c1023trr_closed
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3658336753873) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 1099437277
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf130337330c000c33030cc03000f1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc300e300c8c0f2333c8330e
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 1099437337
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0cffc33f30cc3c33cf00f0c33c30000c03030cc0c33330
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cccff333f0ccc3333ccc30c33330ccc030cc0ccf030cf0c
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33233cc8cfcd300c8cc3203334cccd033c400cd30334c3cd
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3f0e00ccc33330c0383c0e333c8c3f233fc8330e
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 1099437357
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300ccf0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d33c340cf130034cc0dccf333fcccfc3330cccf33000f1
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2333c8cc3230cc8cf3230f34cfcd303340ccd33334c032
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3c3300ccc33330cc383f0e33fc8300e0f0383033
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 1099437377
noncomputable def c1027tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31405b8150000ca4c8183c00034d60581500359e748183c00000c02060f00000a0c0000000000c005307000003006183c00000c01b81500000a0c
noncomputable def c1027tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x56e00d675b611606000d358f5b8180034d63d00580359d6d8458180000d63d00000359d4054014c0000d61d81860000358f5b8180000d63d
noncomputable def c1027tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1963083009) c1027tlll c1027tllr
noncomputable def c1027tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x54d675b8181b6c359d6e04581b0d675b816e06c359d6e0456db0d675b8181b80359d6d8400050d675b810056c359d6e05b6db0d675b81
noncomputable def c1027tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2061800000f2a0053000001c08000500000c0e0001567508098581b4d675b8115b6d359d6e05b6db4d675b8181b6d359d6e05b81b4d675b81
noncomputable def c1027tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1491652270977) c1027tlrl c1027tlrr
noncomputable def c1027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482548390517601) c1027tll c1027tlr
noncomputable def c1027trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b6e0003298566db80000a615a06e00002985615b8000ca615801600d6755426e06000033ca858180002983e6e060000a60f856e000029856
noncomputable def c1027trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b6db0035a0766db8000d35568015b0035a07615b6c00d681da06e00000d55a00580359e615856e00000d55a6db800003556856e00034d55a
noncomputable def c1027trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570509099178070) c1027trll c1027trlr
noncomputable def c1027trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x500359d3381b6c34d681d8581800358f7a000016750240c56db0d35a0761606c00d681d9b81b0035a0760056c34d681d9b6db0d35a076
noncomputable def c1027trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x206e00d359d630058034d6758c56e00d359d636db8034d6758db6e000359d636e06000d6758c016000359d6315b8000d6758e06e000359d63
noncomputable def c1027trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96860105973091) c1027trrl c1027trrr
noncomputable def c1027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570487624540278) c1027trl c1027trr
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 483888195440426) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x359d0d35800d60034d67500000c0000), (unpackWindows 16 3 6 0x81b81b6e015b8001606e06c581b81b6db6db15b6c015b6e060581881860014c000140000), c1027t⟩
theorem c1027tlll_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlll.values = true := by
  decide +kernel
theorem c1027tllr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tllr.values = true := by
  decide +kernel
theorem c1027tll_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1963083009) c1027tlll c1027tllr (by decide +kernel) c1027tlll_closed c1027tllr_closed
theorem c1027tlrl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlrl.values = true := by
  decide +kernel
theorem c1027tlrr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlrr.values = true := by
  decide +kernel
theorem c1027tlr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1491652270977) c1027tlrl c1027tlrr (by decide +kernel) c1027tlrl_closed c1027tlrr_closed
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482548390517601) c1027tll c1027tlr (by decide +kernel) c1027tll_closed c1027tlr_closed
theorem c1027trll_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trll.values = true := by
  decide +kernel
theorem c1027trlr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trlr.values = true := by
  decide +kernel
theorem c1027trl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570509099178070) c1027trll c1027trlr (by decide +kernel) c1027trll_closed c1027trlr_closed
theorem c1027trrl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trrl.values = true := by
  decide +kernel
theorem c1027trrr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trrr.values = true := by
  decide +kernel
theorem c1027trr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96860105973091) c1027trrl c1027trrr (by decide +kernel) c1027trrl_closed c1027trrr_closed
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570487624540278) c1027trl c1027trr (by decide +kernel) c1027trl_closed c1027trr_closed
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 483888195440426) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 1099437537
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffcccff0cffccf3f330fc333f0c3fccfcf3303ccccf033f0000c330300ffc0c0fc
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3300ccc33330cc38cff20c0383f0e333c8c032303c80ccd033c4c0cd03f34c3f2
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 1099437557
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc330e00cccccf2300c8c0f20c0380ccd033c4c0cdcccf00030cc0c3303c003c4cccd
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1099437577
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158000e87400000032810001b824a040000e9b815b3a600016333e9800058c00000000600ac38000180b38e0000600be98074eec
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00018380560000382759c0000e0bd670000382017c3a6f365d9f0e9bcd9f59c000e875d670e9bcd9f59c3a6f367d9f0e9bcd9
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2020513692189) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x767c000e74bd9f000bb4e017c3a76d3bd6700039d2759c002ed3bd67000bb4eb3ac0001cbb3eb000072e017c3a6e709d9f000bb4e
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33eb0074dbb000a01d36ceceb0074dbb2fac01d36ecbeb0074776b3b201d3db8bec8074f6ecfb201d3db80005370483
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4234569333202) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 758583078) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe9b00e94dc00018000), (unpackWindows 14 3 5 0x3d9f3b3e017d9f64becd9d9cfac5f5aceb7ace759c02b00028000), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2020513692189) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4234569333202) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 758583078) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 1163437237
noncomputable def c1031tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f3003c033000c303030c3330
noncomputable def c1031tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c0cf03000c0fc33f03fc300c
noncomputable def c1031tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3312) c1031tlll c1031tllr
noncomputable def c1031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc7cf1c3c4cf10fc4fcc0f333ccc330f0cfc300cc33300f1
noncomputable def c1031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1031tll c1031tlr
noncomputable def c1031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec0383f233cbcf2cfc80f20ccb33200cb0cd0f373cdc0cb0f2
noncomputable def c1031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccffcecf38fce0ccfccec338ccefc3830ecc38f0e03383ce
noncomputable def c1031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1031trl c1031trr
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tlll_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tlll.values = true := by
  decide +kernel
theorem c1031tllr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tllr.values = true := by
  decide +kernel
theorem c1031tll_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3312) c1031tlll c1031tllr (by decide +kernel) c1031tlll_closed c1031tllr_closed
theorem c1031tlr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tlr.values = true := by
  decide +kernel
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1031tll c1031tlr (by decide +kernel) c1031tll_closed c1031tlr_closed
theorem c1031trl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031trl.values = true := by
  decide +kernel
theorem c1031trr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031trr.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1031trl c1031trr (by decide +kernel) c1031trl_closed c1031trr_closed
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 1163437277
noncomputable def c1032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c1032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8032c0c8332c3343cd03c70f103373cd
noncomputable def c1032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1032tll c1032tlr
noncomputable def c1032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3b00e303830e0fcb3f2c3c8cf2f3c800e
noncomputable def c1032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3383ce033b0ce333b3ce
noncomputable def c1032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1032trl c1032trr
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tll_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tll.values = true := by
  decide +kernel
theorem c1032tlr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tlr.values = true := by
  decide +kernel
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1032tll c1032tlr (by decide +kernel) c1032tll_closed c1032tlr_closed
theorem c1032trl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032trl.values = true := by
  decide +kernel
theorem c1032trr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032trr.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1032trl c1032trr (by decide +kernel) c1032trl_closed c1032trr_closed
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1163437297
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2003c4c0cd300c8f00c000c330300c033f00c
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc033f00cc030e3c3cbf0f20c0380cce
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3300), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 1163437337
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33383333003c8300e00c3800f130334000c000c330300c030c032
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 1163437357
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cccc030e003c8300e03338000d30334300c000c33030003c4c032
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 1163437377
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30cf000c0c303cc0ff0
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cd3f300f1c3c70cd
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e0fcb3f2003b0f20ccb33203c8cf2
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc0ce0c3b30e3c3b0ce
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1163437497
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3230337c0cd0033400f1c03c700cd3ccf0333ccccf33030000c030300c0f3f33c
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038300eff3cb3cf23f3cb000ef33cb0cf2333cb00f2300c800f2033c83cf2
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccecf338fccef333b0cce333383ccecc33bc0ce0c33bc30ec0c38c30e303380cce
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff0f33cccc3333ccccff33330ccc0333c0ccff3ceccf38f3ce3c0cfc333
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1038M : Machine 4 := unpackMachine4 1163437537
noncomputable def c1038tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x851000b767c18712b192800001915221c001dfb22a241c9800b767c0000a9106004c7c000160c00000000600181c00006002c1c0000600887c000160c
noncomputable def c1038tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x6ea152f5ae478dd7ad7ea06ea092f5ae4372892f5ae400392b18e9800385bb8e9894e41925e8c50e5faa5e8c94e5faa5e8c18dd7ad7ea0
noncomputable def c1038tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5558787792524) c1038tlll c1038tllr
noncomputable def c1038tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x30a0179092b1931079085bb9310006d7ad7f2838816a563041c996a5630441057ad4afc4d057ad4afc89057ad4afc85116a56304
noncomputable def c1038tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x68f1dc96f090a316bf54dd68f16bf54dd68f18c96f090001dc7363900016bf646d0a30003241d6858003241d00018c736390a318c96e71
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 142805505) c1038tlrl c1038tlrr
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3790664063716) c1038tll c1038tlr
noncomputable def c1038trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1c980033e4a50d00002c2e94d00002c2e0a3191538460014a91180e00009191c1668580000e0200019090e020014000180e00015191c16
noncomputable def c1038trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x790819288be85116bf82aa68f092f84b668f152f84b650d17ad789694d17ad78961871fb2405600381924c660039faa4c661c996bf82aa
noncomputable def c1038trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9143985585738) c1038trll c1038trlr
noncomputable def c1038trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x6d2b1951e372952372d26ea000b68ee372800b68ee6ea092372d2372892372d26ea16a568c637296a568c638816bf82ca6ea152372d2
noncomputable def c1038trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x94d1faa46f350d0192465b94d0192465b50d1faa46f30001fb212030014192323318dd2b1512678dd2b1512678dc5bb51260015faa3233
noncomputable def c1038trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 29087208734) c1038trrl c1038trrr
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8317735438526) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 700079672834) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 7 0x16bf16edfb24ac552f24bd7ad7ea96a564541922a4400b000c000), (unpackWindows 18 2 7 0x372a1447909a3c78dc63794d14346ea0726388061c006da16003828c0014000), c1038t⟩
theorem c1038tlll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlll.values = true := by
  decide +kernel
theorem c1038tllr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tllr.values = true := by
  decide +kernel
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5558787792524) c1038tlll c1038tllr (by decide +kernel) c1038tlll_closed c1038tllr_closed
theorem c1038tlrl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlrl.values = true := by
  decide +kernel
theorem c1038tlrr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlrr.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 142805505) c1038tlrl c1038tlrr (by decide +kernel) c1038tlrl_closed c1038tlrr_closed
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3790664063716) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trll.values = true := by
  decide +kernel
theorem c1038trlr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trlr.values = true := by
  decide +kernel
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9143985585738) c1038trll c1038trlr (by decide +kernel) c1038trll_closed c1038trlr_closed
theorem c1038trrl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trrl.values = true := by
  decide +kernel
theorem c1038trrr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trrr.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 29087208734) c1038trrl c1038trrr (by decide +kernel) c1038trrl_closed c1038trrr_closed
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8317735438526) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 700079672834) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 1163437557
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc0cce00ccc300e003c80cf200c380ccd00334c0cd0ccf00030cc0c0303c003c4c032
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 1163437577
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3c33c0ff000c0c303cc0c3c
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34032c0cb0cd03c70f103343cd
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00e30383f203cb0f233cb3f2
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38333cccccce3c380cec3383ce
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 3787437217
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30334cccd00c373ff0003c40f0dcf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ccf003cc33330fccc03f30f038cf320c038cc3233f34c03230cc80c33
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 11467437217
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f303fcc0f330c0383333033ccc0323033403cd0f3c00030cc0c030f0003c40332
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 7691453397
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f303f4c0320c03b300c003c73030000c030300c03000fd
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 20491453397
noncomputable def c1044tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa044f2a15e780006a0579e044da815e7cd136a00001344c600aaa800040c00000000600aa38000180579e00006015ea800040c
noncomputable def c1044tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155344f3e00550113cf82ed4044f3e37b50113cf8579e89a3930008811346457aa044d0d15eacd13434579e0023930008cd13464
noncomputable def c1044tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1506057126964) c1044tlll c1044tllr
noncomputable def c1044tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17689e76a400022798950154000ea74002a279da9ded48e5f3e00000003281ded5344f3e00552397cf82ed48e5f3e00002263281
noncomputable def c1044tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36af000dabd2abc000eaf76af0003abd2abc0036af4bbdf2f9da9def689e76a4002f2f9da90177cbe76a77bdf2f9da9
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806818913705) c1044tlrl c1044tlrr
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804581883128) c1044tll c1044tlr
noncomputable def c1044trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2abd344de8b6af00007a22abc044de8b6af01137a2000a044d438002cd1350edabc89b6af40550000382000a0001438aaf00007a2
noncomputable def c1044trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xded53473d78bb5011cf5eded40473d78bb54d1cf5e015489a3d38bb52268f4e01540023d38bb50008f4eded40023d3b7b52268f4e
noncomputable def c1044trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757908768674) c1044trll c1044trlr
noncomputable def c1044trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdabc89a1fc8bbda397566def68e5d59b6af00087f22ef7344d59b7bdcd135662ef6044d59b7bd81135660177344d59805da397566
noncomputable def c1044trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36af22689d72abc002275f6af00089d72abc89a275c00022689c7dabc0472efcaaf4d1cbbfdabd3472efc05500089d7
noncomputable def c1044trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734172138431) c1044trrl c1044trrr
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25099842918) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734207072957) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9a3804711cbcd13022689a00040000), (unpackWindows 10 3 5 0x36af155edef65dec05def6a2ed402a80028000), c1044t⟩
theorem c1044tlll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlll.values = true := by
  decide +kernel
theorem c1044tllr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tllr.values = true := by
  decide +kernel
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1506057126964) c1044tlll c1044tllr (by decide +kernel) c1044tlll_closed c1044tllr_closed
theorem c1044tlrl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlrl.values = true := by
  decide +kernel
theorem c1044tlrr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlrr.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806818913705) c1044tlrl c1044tlrr (by decide +kernel) c1044tlrl_closed c1044tlrr_closed
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804581883128) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trll.values = true := by
  decide +kernel
theorem c1044trlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trlr.values = true := by
  decide +kernel
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757908768674) c1044trll c1044trlr (by decide +kernel) c1044trll_closed c1044trlr_closed
theorem c1044trrl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trrl.values = true := by
  decide +kernel
theorem c1044trrr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trrr.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734172138431) c1044trrl c1044trrr (by decide +kernel) c1044trrl_closed c1044trrr_closed
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25099842918) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734207072957) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 7691453597
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10ccf3333c003c43330000c3303000cc3303c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0cc38c0cf0333cccf2033f4c032303c8300e
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 20491453597
noncomputable def c1046tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040002623281001e04c5352eac0131ab0c33004c6ac0007c5314d4000a04c6aa0aa9800048cc32600012330c3800018000000000600aa38000180000114c4600aac0131ab0
noncomputable def c1046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa04c5438002c53150e66180000e08055000038256180000e08002800050e561898d6f855752635be165d498d6f85986000399d0154000e675586000399d015498d6f859862635be1
noncomputable def c1046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40064917) c1046tll c1046tlr
noncomputable def c1046trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x661800271180552629c4665d400271180550009c4655d400271195860009c46bab114c589b0cc01316262ab114c5898aac0131626bab0000189b0cc0000626bab004c589b0cc4531626
noncomputable def c1046trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158600098cf6618002633c00026298bfbaaf14c555b0cbc5315560154002633eeab8131556c32e04c55599862629c4665d498a71195862629c462aae04c5558aabc531556
noncomputable def c1046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474555976774) c1046trl c1046trr
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365667366) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4531026298a40048000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c1046t⟩
theorem c1046tll_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tll.values = true := by
  decide +kernel
theorem c1046tlr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tlr.values = true := by
  decide +kernel
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40064917) c1046tll c1046tlr (by decide +kernel) c1046tll_closed c1046tlr_closed
theorem c1046trl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046trl.values = true := by
  decide +kernel
theorem c1046trr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046trr.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474555976774) c1046trl c1046trr (by decide +kernel) c1046trl_closed c1046trr_closed
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365667366) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 6155477217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0ccc0f333b00e30380323ff7ffdc0cbcce
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 20491477297
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f1c3c00cc00c0c3003c30cc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcccef33803fc0cb00e03f70fd00c8c0e
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 24459477217
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3fc0c80fdc3f40f100c0c30c3c4c0e
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 24523477217
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3f4032c0cb0f100c0c3003c40fd
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff3c3033b0ce0f0cfc3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 24779477217
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc300e0cf0f303f03cf4c0fd000c33030003c4c032
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 25099477217
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0fcfffdf3f4ffdc0c80fdc3f40f100c0c30c3c4cfd
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 25163477217
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3f4032c0cb0f100c0c3003c40fd
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffccc3f03ff3f3333bcce0fccff3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 25419477217
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce003b00e3038032cff4ffdfff7032
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ff383f3cfcf3ce333bcce0f38fce
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fc0ffc3ffcff
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 11493217
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4310000de740540df19b1000037c565400000032810001158ca04054000379d621801be280002806f8a02a1801be281883800018000000000600a8380001800000f8ac602686006f8a0
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x622601bd11a689806f4462a1801bd1190c4000363e44d0000d8f8a89806f446000af8ad039886000040e9a1800010390c4000038244d037c66c40540000382000a00010380540df162e
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152139598257) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf100def8ac0018000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152139598257) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 11501217
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf338c0e333b032c3f4032c03bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 1291509297
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8c0ecfcb0320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 2571509297
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7ccc00c7c3000c0c3033330f1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec03f3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 3851509297
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2303b3f2c0c83f23fcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 7691509297
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7ccc03c7c3000c0c3033330f1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b00f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 8971509297
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4032c3f70f103f4cfdf0c7ccc30c7c3000c0c3033300f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3b00fcf3b0ce0f38fce303bff2003b3f2f0c83f23fc80ce
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 10251509297
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32f3f70fd33f4032c3c7ccc03c7c3000c0c3033300fd
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec03f3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 14091509297
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc8c0ecfcb0320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 15371509297
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7ccc30c7c3000c0c3033330f1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 16651509297
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7ccc03c7c3000c0c3033330f1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 20491509297
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff03333cf000c0c3033c0ff0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40fdff300f1c3c70fd
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bff2003b3f200cb0320fc8ff2
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfcec3383cecf3bfce
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21771509297
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c7ccc00c0c3033300f1
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ef038ff2c0c83f2cfcbff2
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 1291509497
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4cfc00c303030c3cfc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c0ef03b3f2c3f70320fc8ff2
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 2571509497
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7cfcc0c7c3000c0c3033f30f1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef03f3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 3851509497
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c0ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 8971509497
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f0f40fdc3f40f1c3c4cfc00c0c30f3f0c3d
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef03c0cec338cce003b00ecfc8ff2ffc8c0e
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 10251509497
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 14091509497
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7cfc03c7c3000c0c3033f30f1
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 15371509497
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd03c7cfcf0c7c3000c0c3033f30f1
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 16651509497
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7cfc03c7c3000c0c3033f30f1
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0ff3cec3383ce3f3800e3038ff20fcb3f2ffc80ce
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 20491509497
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fffc8c0ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 21771509497
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3f4cfdf3f40f1c3c4cfc00c0c30f3f00fd
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23051509497
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3038ccef33bff20fcb3f23fcb00e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 75517237
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fdc0c83c3c3c70cc03c400c00c0c3003300fd
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 75517277
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30038032c0c8c0e03f40f1c3c40cc00c0c30c3330fd
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 75517337
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ccfc33f30cccc03f30cc3c33c3000cc33030000c030300f0c03330
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccc33330c0cccfc3000cccc330c30cccc30cc0c30033300ccf030cf0c
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffd300c8ccfd303f40cfd30ff400f1033c4cfcc30f3333cccff3000fd
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c3f0e0f038330e00f0cc3f233fc8c0f230cc8cf32333c8300e
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 75517397
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3fc43f1cfc7ff103c40ccc3300f000c0c30c3c30f1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c33c0ff03cf0fcce0c0cc0ec0cb00e333b303
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 75517477
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f70320f0c0f1c3c40fc00c0c30c3f00fd
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 75517537
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa60071cd8016c000e3314cb00038cc000a01c73600004731ca000000000600aa38000180628e00006000040e398bc
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x531438e6ac54c5000399d015438e6ac40000e39795aa9801c73600000003281000198e4a04055000399d
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693828193496) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa600715665314000d9195550003646015438e59198a6000050e01540000e094c50000382000a000143aaa6000050e
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa9801cecacaa60073b2b629801cecac000472f40362aa01c559aaaa8071566000b1cc55980028073b2b
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963476838) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465940941489) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe398e6201c40018000), (unpackWindows 11 3 5 0x155558aa9555aa98c530aa62aaa531402a80028000), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693828193496) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963476838) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465940941489) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 75517557
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103f43f1cfc4ff1c3f00f100c0c3003f30f1
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc33038cce00cb032c03bcce
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 75517577
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c40fdc3f4cfcf3f00fc00c0c30c3f00f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3cf38fce0f0c0cec33800ecfc8ff230383ce
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 75517597
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f70320f0c0f1c3c40fc00c0c30c3f00fd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 139517217
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f03230383c3c3c40fd00c0c3003c70fd
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 203517217
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3033800e303b0ce00c80fdc3f40f100c0c30c3c7032
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 2827517217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdc0c803d03f70fd00c40f100c0c30f0c30f1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033f0cf0f0f3c330380c3c30cfc3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 4107517217
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0c00e303b3c300c80fdc3f40f100c0c30c3c7032
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 10507517217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3c40fdc3f4ff0ffc0cf000c0c30f3c00f1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33cc0e0f0f332c0c83323ccb3c3
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 15627517217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c3f4c3d03f40f100c0c30c3c7032
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 16907517217
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c330383c33f0c0fdc3f40f100c0c30c3c7032
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 20747517217
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab001bef426ac006fbd0c2b001bef400003eefba000000000600aa38000180c28e0000600002806fbd0
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56140000e095850df79e101540000e080550df79e1000037dda54055000389d5614000e2755350df79e1
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98529921) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac006f55e2aa601bd57a6a9806f55ec2a601bd5795850003c3e9ab0000143b0ac000050e54d4000f0f80550df7c3e
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5628000df1c0040df77b70168000df1e6ac0071a2b0000fbb500c0028071a2b2ab001c68af0ac0071a2b
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737080670) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf77dde01bc0018000), (unpackWindows 11 3 5 0x185626ac1558c2a7354caa9ab0a54d402a80028000), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98529921) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737080670) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 22027517217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c8ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc3ff0c0fff3383c3c038c0e333b3c3
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 395517237
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3543aeaf200000eba71400003ae9cd15f80eba734928e0000603f04000018000000000600aa380001806a8e00006015f8000040c
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15f800036a10354000ea760d50003a9d5494000ea740000003281cabe000e1500070075ee8fc1c01d7ba00550003a9d
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256215452616) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x354000e558002800050efc1a0001439aa9000050e01540000e0a0d50000382fc1b5d5f2a40000ebd6b957e03af5ae55250000382
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aa90075d2b000a01d74ac0068075d2bfc1a01d74ac006807557603723ae957a0dc8eba55e6e5401d7fabf068075576
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256200022358) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1836416169) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d7401d40018000), (unpackWindows 14 3 5 0x32afc1b90372d5495f87e0d001adca952541aa035402a80028000), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256215452616) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256200022358) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1836416169) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1098M : Machine 4 := unpackMachine4 395517257
noncomputable def c1098tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5984230036e0756000052a075338d600004230036e07561f7ca9436e07544c8df2a50db81d5130a6108c00db81d580052a50db81d51300000020753383000000000036e04052358a1c0000003000000000000000c00014a1c0000003006235870000000c0057ca9436e07544c
noncomputable def c1098tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x188d66000db8108c2988d600024e6251f7ca6000db8108c0052980036e0423057ca6000db8108c8df2980036e04230a6235a075338d605988d681d4ce358237df2a075338d6015f7ca81d4ce3581f7df2a075338d606237ca81d4ce358188d69400000d46c
noncomputable def c1098tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6177745485925728) c1098tlll c1098tllr
noncomputable def c1098tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5988d60000036c74000015d4ce35f2942358a0000036c7635a55000000090d00014a0000036c74a6235800000db1d000000000003140637df29b809398946237ca6e024e625057df29b8093989400014a6e024e6250015f29b809398947df7ca6e024e6250000001d4ce0c501
noncomputable def c1098tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x237ca6036e02633914a62375338d7d6457ca6036e0263396235980000098ce4014a6036e0263397df2980db8098ce588df7dd4ce35f292988df75338d7ca5f7df7dd4ce35f290057df75338d7ca457df7dd4ce35f298df7df75338d7ca566237dd4ce35f29
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 96607989358377) c1098tlrl c1098tlrr
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1612910440433817748) c1098tll c1098tlr
noncomputable def c1098trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x42358a0000001c096623580000007028d66100db81d4e3452984036e07538d7ca6100db81d4e340005280000007028d66100000db8e0452984000036e3817ca6100000db8e05f2a55000db809758d662375338d7d6452a55000db809750000100000db8e0400004036e07538d
noncomputable def c1098trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x188df7e075338a362988df81d4ce28d9f7df7e075338a360057df81d4ce28d857df7e075338a368df7df81d4ce28d852988c00db816267ca6230036e05898000016075338a0e0108d60000002839842358000000a0e8d6623000000589800057e075338a36
noncomputable def c1098trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1374389537294) c1098trll c1098trlr
noncomputable def c1098trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x4235800036e02b6108d60000db80aca6235800036e58229842300000359b966108c00000d66e0000050000db80ae37df29b81d4e53a6237ca6e075394e857df29b81d4e53a00014a6e075394e8015f29b81d4e53a7df7ca6e075394e800108c00000d66e
noncomputable def c1098trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1f2988c00036e05b8d66230000db816e37ca9436e024e5315f2a50db809394df7ca9436e024e5314a6230000db816d88d661b81d4ce436235a5000009394df7ca61b81d4ce430052986e0753390c57ca61b81d4ce438df2986e0753390c014a9436e024e53
noncomputable def c1098trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 118142324291) c1098trrl c1098trrr
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1612913053730572854) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2245476373280022361) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x36e00db81d0000db6e075381d4ce0db809000009000003000000), (unpackWindows 41 4 6 0x6235a58df2a57df2a515f2a50052a58d66237ca62314a6235984232984230004235988df2988df6237df8df7df7df7df15f7df0057df00015f6235988df2987df29815f2980052985988d62988d66108d60108d68d66107ca61014a6100000106237ca8df7ca7df7ca15f7ca0057ca42358a00014a000005000000), c1098t⟩
theorem c1098tlll_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlll.values = true := by
  decide +kernel
theorem c1098tllr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tllr.values = true := by
  decide +kernel
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6177745485925728) c1098tlll c1098tllr (by decide +kernel) c1098tlll_closed c1098tllr_closed
theorem c1098tlrl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlrl.values = true := by
  decide +kernel
theorem c1098tlrr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlrr.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 96607989358377) c1098tlrl c1098tlrr (by decide +kernel) c1098tlrl_closed c1098tlrr_closed
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1612910440433817748) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trll_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trll.values = true := by
  decide +kernel
theorem c1098trlr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trlr.values = true := by
  decide +kernel
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1374389537294) c1098trll c1098trlr (by decide +kernel) c1098trll_closed c1098trlr_closed
theorem c1098trrl_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trrl.values = true := by
  decide +kernel
theorem c1098trrr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trrr.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 118142324291) c1098trrl c1098trrr (by decide +kernel) c1098trrl_closed c1098trrr_closed
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1612913053730572854) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 3) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2245476373280022361) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 395517277
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8bae745c0822eb9d1700a8b8e745c0822e39d17000eb8e745c00000b9b06000000e7471400000000600a838000180820e00006000002e74714
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x544e8b9ddbc113a2e7740004d832810150000e676f04000399d822f3a2e1300ebce8b84c822e000e1300eb800384c2a2f3a2e1300000003281
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63265260992) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d782e7442e015145ceec91780e7442e75e039d10b91782e7442e45e00001039d78000040e01500000e0af040000382000a0001038002ae6c40e
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x145cd8ec002d173a2345e145ce88dd785173a23000a01ce88d1780073a23001c01cef4af045173bd2001d45cef49d780073a23
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3230889622482) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961408989) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5ce839d28b980735cd93a2c0018000), (unpackWindows 10 3 5 0xebc1172a2eebc1178000ebc1002a00028000), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63265260992) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3230889622482) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961408989) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 395517337
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccfc33ff003c333c30000c33030030c33f30
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0ccc32333f4cffd300c8cf32
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 395517377
noncomputable def c1101tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc61185778a3c618440000283000000d7792143184435de28f000003d7203000000000000c005307000003006184400000c00c61100000a0c
noncomputable def c1101tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14c0d779b6074c8c35e1517186118578545c74c8e15e1517053235de3d45c0001e15de3d2186110000d45c74c8c0003517186110d78545c
noncomputable def c1101tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30290710344) c1101tllll c1101tlllr
noncomputable def c1101tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x574c85779b603186035de6d8186180d779b600053215de6d8053180d779b6031d3035de6d81874c0d779b6075d3035de6d81d3180d779b60
noncomputable def c1101tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61845785785e1861885779b606184400d785e1d31885779b6061d3215de6d81d74c85779b6014c6215de6d80c61885779b60
noncomputable def c1101tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 219131470650208) c1101tllrl c1101tllrr
noncomputable def c1101tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95984155073376) c1101tlll c1101tllr
noncomputable def c1101tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x15d5de6dd310053000035c7400005de3d71d00015779b74c400000000c5016184400d72a10c6115e15ca846184578572a1000005c80c501
noncomputable def c1101tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x186180000d74561d75779b74c5d75d5de6dd313186000035d14575d5de6dd3174c75779b74c4c61d5de6dd3161875779b74c4c75d5de6dd31
noncomputable def c1101tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91385594567985) c1101tlrll c1101tlrlr
noncomputable def c1101tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53185de6dd6131d31779b7585874c5de6dd6175d31779b7584014c5de6dd616186035e15d14c618857857456186215e15d14574c5de6dd61
noncomputable def c1101tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31860000044a800053d720c0e00531e3d78c8800005de4870231861779b758586185de6dd610053000001c08000500000c0e
noncomputable def c1101tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 513576584797537) c1101tlrrl c1101tlrrr
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217806607505221) c1101tlrl c1101tlrr
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217776320268932) c1101tll c1101tlr
noncomputable def c1101trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc618000298463186215de44a853180002984674c60000a611986185e15d12a3186000d744a986180035d12a31861785744a8c6180d77912a
noncomputable def c1101trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53185de2984674c6215ca6118c618857298466186215ca611986180d72984614c6035ca6119d3180d7298463186035ca6118531885729846
noncomputable def c1101trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428912614217798) c1101trlll c1101trllr
noncomputable def c1101trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x186180d785152618600003454853185de3d15274c6035e1454986185e1518463186000d461198618003518463186178546119d3180000d152
noncomputable def c1101trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31d7435de31b9861d0d778c6e15d7435de31b9d31d0d778c6e6186215e14548015d0d778c6e14c7435de31b8c61d0d778c6e
noncomputable def c1101trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 513577248641362) c1101trlrl c1101trlrr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 513576584517702) c1101trll c1101trlr
noncomputable def c1101trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1875d85778c6e6187615de31b8575d85778c6e31d7615de31b9d31d85778c6e75d7435de31b8015d85778c6e14c7615de31b8c61d85778c6e
noncomputable def c1101trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x75d3178578de8c74c5e15e37a61d3178578de9d74c0035e37a15d3000d78de8c74c0035e37a61d3000d78de8574c5e15e37a
noncomputable def c1101trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518271647845486) c1101trrll c1101trrlr
noncomputable def c1101trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x78f5c80331d3178546239874c5e15188e75d3178546238014c78f5188e31d3000d46239874c0035188e75d3000d46238574c5e15188e
noncomputable def c1101trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x618617857798dd3185e15de63318617857798d86180035de6314c6000d7798dd3180035de633186000d7798c53185e15de63
noncomputable def c1101trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21478366771) c1101trrrl c1101trrrr
noncomputable def c1101trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95983932610702) c1101trrl c1101trrr
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 430308704357486) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428912614052138) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x215e10d78615de0d779785778f5c00d75de3cf5c80000c0000), (unpackWindows 20 3 6 0x75d75875d31d74575d61874c61d74c74531d00575861831861d31814c61d74c61d30c74c15d30014c000140000), c1101t⟩
theorem c1101tllll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllll.values = true := by
  decide +kernel
theorem c1101tlllr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlllr.values = true := by
  decide +kernel
theorem c1101tlll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30290710344) c1101tllll c1101tlllr (by decide +kernel) c1101tllll_closed c1101tlllr_closed
theorem c1101tllrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllrl.values = true := by
  decide +kernel
theorem c1101tllrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllrr.values = true := by
  decide +kernel
theorem c1101tllr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 219131470650208) c1101tllrl c1101tllrr (by decide +kernel) c1101tllrl_closed c1101tllrr_closed
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95984155073376) c1101tlll c1101tllr (by decide +kernel) c1101tlll_closed c1101tllr_closed
theorem c1101tlrll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrll.values = true := by
  decide +kernel
theorem c1101tlrlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrlr.values = true := by
  decide +kernel
theorem c1101tlrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91385594567985) c1101tlrll c1101tlrlr (by decide +kernel) c1101tlrll_closed c1101tlrlr_closed
theorem c1101tlrrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrrl.values = true := by
  decide +kernel
theorem c1101tlrrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrrr.values = true := by
  decide +kernel
theorem c1101tlrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 513576584797537) c1101tlrrl c1101tlrrr (by decide +kernel) c1101tlrrl_closed c1101tlrrr_closed
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217806607505221) c1101tlrl c1101tlrr (by decide +kernel) c1101tlrl_closed c1101tlrr_closed
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217776320268932) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trlll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlll.values = true := by
  decide +kernel
theorem c1101trllr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trllr.values = true := by
  decide +kernel
theorem c1101trll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428912614217798) c1101trlll c1101trllr (by decide +kernel) c1101trlll_closed c1101trllr_closed
theorem c1101trlrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlrl.values = true := by
  decide +kernel
theorem c1101trlrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlrr.values = true := by
  decide +kernel
theorem c1101trlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 513577248641362) c1101trlrl c1101trlrr (by decide +kernel) c1101trlrl_closed c1101trlrr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 513576584517702) c1101trll c1101trlr (by decide +kernel) c1101trll_closed c1101trlr_closed
theorem c1101trrll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrll.values = true := by
  decide +kernel
theorem c1101trrlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrlr.values = true := by
  decide +kernel
theorem c1101trrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518271647845486) c1101trrll c1101trrlr (by decide +kernel) c1101trrll_closed c1101trrlr_closed
theorem c1101trrrl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrrl.values = true := by
  decide +kernel
theorem c1101trrrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrrr.values = true := by
  decide +kernel
theorem c1101trrr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21478366771) c1101trrrl c1101trrrr (by decide +kernel) c1101trrrl_closed c1101trrrr_closed
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95983932610702) c1101trrl c1101trrr (by decide +kernel) c1101trrl_closed c1101trrr_closed
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 430308704357486) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428912614052138) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 395517397
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdcffc00f0c003c73f30000c33030cf0c333f0
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30f0380c030cf0ccf3233ff4c032330c8300e
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 395517477
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4f0fcfc3f000f10fcf0ff3c000c3303003cf3ff3c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0ff00e0cf0cf3c33cfcbf3f2300cbc0320cfc8300e
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 395517497
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0320c03800f1000c3303003cf0c0fd
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1105M : Machine 4 := unpackMachine4 395517537
noncomputable def c1105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x1469380000cf911ba84e000033e440a2899d4254e8f00000a54ea12a2800002ad78aca8a028a26f15953a3c0000003226068500000044c0d0600000003c4a341801c0a0e00000060000000000000180028a0e00000060000000151e20180000000b5e251a14
noncomputable def c1105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x18a86e0cfc376a06489bbb830dda819226e0cfc376a050dd44377061a7051a7d0ddc1869c2ea1b833f0dda81137500019f869c50dd400067e1a70005140cfc35e68001452b2a7509300000aed6bc4a5c0a28d00067e1a71137510ddc1869c
noncomputable def c1105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89370931315276) c1105tlll c1105tllr
noncomputable def c1105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0xa28d3b830d7be000000000030a012ea22032261ab818a888ed6bc6ac8648a2032261ab818a8880c8986ae0648a23b5af1ab20d3e4f061bb82b4001453b5af15b10d3e4e7e1bb82b462a1bbb830dda81ba84e7e1bb82b46ea13c186ee0ad0ba888ed6bc6ac8
noncomputable def c1105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x223245061bb5add0a5d44186ed6b74297507e1bb5add001454186bd89a6232447e1bb5add14c541f86ed6b740051400003221d88e0500000c887400000750951e1500000181a0c280400000946830a01000003c565478540000a7e1af2e29
noncomputable def c1105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16173435393) c1105tlrl c1105tlrr
noncomputable def c1105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 52502706199426720) c1105tll c1105tlr
noncomputable def c1105trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x291303450380000af128d140e5111c00000050380000a00000140e4511c00000050380000a54788140e00145000000380829750b5e356f1114c542d78d5bc445315044c356f1188c911130d5bc442975044c356f1188c912d78d5bc4623814000000e02
noncomputable def c1105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x19226e0c89850d62ea1b83226143580052e0cfc350be2ea2200000dc1f828a34ed6bc7c960a298bb830d42f913750001914e6250dd4000645398800514b5e253436001452b2a3c9888005140c89834360a28d00064539899228800003707e
noncomputable def c1105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89370930390562) c1105trll c1105trlr
noncomputable def c1105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x18a8887e1bb6506648a24186ed941851a7d0ddad4ef244dd44376b53bc9437510ddad4ef2648a21f86ed9419444640cfc344ee451193b830d13b98a86eed6bc50d66489bbb5af14358ba86eed6bc50d645119033f0d13b944464ee0c344ee
noncomputable def c1105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x52f0ddad78a30a298c376b5e28d144650ddad788b4511c000644c0ad4447000191302b511194376b5e22c0000084a8f1003000002b2a3c400e232450ddc1890e88c9100067e2438297500019f890e14c5443770624380000a00191302b
noncomputable def c1105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 111051294520337670) c1105trrl c1105trrr
noncomputable def c1105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 111049440820220118) c1105trl c1105trr
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 23385583170312925) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 7 0x77061833f0e1bb82ed6bc830dd9f86ee1bb5ab5e2b5af12953a840033eaca9d4254e832261e2b2a75095000c8ab2a3d0951ef128d22606951e200000600000), (unpackWindows 23 3 7 0x315110ba888c91441469f2888e114470c54372ea1bb244dd444648a2320a298a86ea113750298a80a5d444648828a340029788e05000a280000a00000), c1105t⟩
theorem c1105tlll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlll.values = true := by
  decide +kernel
theorem c1105tllr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tllr.values = true := by
  decide +kernel
theorem c1105tll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89370931315276) c1105tlll c1105tllr (by decide +kernel) c1105tlll_closed c1105tllr_closed
theorem c1105tlrl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlrl.values = true := by
  decide +kernel
theorem c1105tlrr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlrr.values = true := by
  decide +kernel
theorem c1105tlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16173435393) c1105tlrl c1105tlrr (by decide +kernel) c1105tlrl_closed c1105tlrr_closed
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 52502706199426720) c1105tll c1105tlr (by decide +kernel) c1105tll_closed c1105tlr_closed
theorem c1105trll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trll.values = true := by
  decide +kernel
theorem c1105trlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trlr.values = true := by
  decide +kernel
theorem c1105trl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89370930390562) c1105trll c1105trlr (by decide +kernel) c1105trll_closed c1105trlr_closed
theorem c1105trrl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trrl.values = true := by
  decide +kernel
theorem c1105trrr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trrr.values = true := by
  decide +kernel
theorem c1105trr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 111051294520337670) c1105trrl c1105trrr (by decide +kernel) c1105trrl_closed c1105trrr_closed
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 111049440820220118) c1105trl c1105trr (by decide +kernel) c1105trl_closed c1105trr_closed
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 23385583170312925) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 395517557
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdcfff000f1033c730fc000c3303003cf333fc
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3f0e0cf0ccff233ff4c03230fc8300e
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 395517577
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ce80038cc0000000ca068ca0e7abb0000e39e96f328e80038cc000039e9e5000a0e7abb000000000600a838000180620e000060328a0e7abb0
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28c4000038200013d3ce091464f57cd165193d5f344054000038246513d5f3459944f57cd1a310000e6740004f57cd106513d5f3441464f57cd1
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548593053) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1940073eea465001cfba800c8e7a45eca3239e917a8cc8e7a45e002839e98bb28a000364645180001039946000040e00013d2e87a8ca0003646
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11460073d23651801cf48d9460071a76000a01cf48c1460073d23665001c69d81460071a76051801cfba81940071a76465001c69d91460071a76
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1757715840746) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf401cc0018000), (unpackWindows 16 3 5 0xa333946400cd194ca280051946228c0518cca11940328a31002a00028000), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548593053) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1757715840746) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 459517277
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb6e39d1b06f0b8e746c1bc14000e6740000e747950154000e67405b8e746c10000000ca06edb800384cbc2e000e1320a3800018000000000600aa38000180016e39d20f000051e8281
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6de001ce8ae1780073a2b000a01ce8acb780073bd200013a3d00cb780073a2b6dda01cef48002ce8fba22dda01cef49b78000050ebc140000e08002800050e85e0000143a1768073bd2
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7400e73a3c0018000), (unpackWindows 13 3 5 0x5e17bb6e02de17836f02de10bb5b7696edbc1402a80028000), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 459517337
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc400f13f030f00c0f030ff0c0003333f0cffc33c30000c33030cfcc0300c
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c3c0e0f3c8300e0330ccc3233cc8cffd303f4ccfd300c830f2
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 459517377
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f40331003c40f3dcffc0f00c000c33030ccfc0ff0c
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30f0380cc30cf0c3cf2300c8cf320c3c8300e
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 459517537
noncomputable def c1111tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa60e75cb053193abf2c18c64eafcb02a993abf2c19b54eafcb0ded53abf2c36a64eafcb02ed53abf2c0000727579401553abf2c18a3800018000000000600aa3800018000013abc6015b54eafcb0
noncomputable def c1111tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x633601cebf0002df93afc631801cebf18c60e757ec531801cebf14cd8073afcda9839d5fb19bf80039dc2a9839d5fb005f8efc9c4531839d72c18c60e75cb0633e000e7714c60e757ec
noncomputable def c1111tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755427191984) c1111tlll c1111tllr
noncomputable def c1111tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bdd5f9da956f757e76a59bdd5f9da9633757e76a76add5f9da9533757e76a4bbdd5f9da9017757e76a58c50003b9d000b57e76a40000efc8950001578ca0400072282810154000ee74aadd5f9da9
noncomputable def c1111tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xded53ae76c4aa64eb9db156d53ae76c40554eb9db12ed53ae76c59b54eb9db1531957e76c4aa655f9db1da9957e76c59b555f9db12ed557e76c55b555f9db1ded557e76c58c655f9db1
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907166129) c1111tlrl c1111tlrr
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1111tll c1111tlr
noncomputable def c1111trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbb50e7563e000b7e47e880550e7563e63180001438002800050e53180001438002ceaf50e01540000e094c60efcdb163183bf36c4aa60efcdb153193ae76c58c64eb9db1da983bf36c58c50000382
noncomputable def c1111trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x66d401cd958aa6007365653183bf19394c6000364eda983bf19395b50073656ded5c9d58f95b5727563e66d5c9d58f8055727563e66d439d58fb7b50e7563e2ed5c9d58fb6a6000364e
noncomputable def c1111trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491710989886) c1111trll c1111trlr
noncomputable def c1111trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdef73abd598aad8e7556656f73abd5998cdceaf5662ef73abd5999bdceaf566dab73abd59805dceaf5662ab73abd598aa65f9365656d57e4d9599b55f93656da997e4d9594cdceaf566
noncomputable def c1111trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x531801df8ad8c60077e2b00017e4500d4cd8077ff2633601dffc80028077e2b531801dffc94cdf2755666337c9d5598aadf275566533639d55998cd8e75566dab7c9d55998c60077ff2
noncomputable def c1111trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757440456038) c1111trrl c1111trrr
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755412502102) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755494579633) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x77e0077e4ea39d6fc98073bf233abc0018000), (unpackWindows 21 3 5 0x6f7b66f6adecbbdb19b5337b56caad80bb6318a6336a6154cded4cda95b5176a631402a80028000), c1111t⟩
theorem c1111tlll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlll.values = true := by
  decide +kernel
theorem c1111tllr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tllr.values = true := by
  decide +kernel
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755427191984) c1111tlll c1111tllr (by decide +kernel) c1111tlll_closed c1111tllr_closed
theorem c1111tlrl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlrl.values = true := by
  decide +kernel
theorem c1111tlrr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlrr.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907166129) c1111tlrl c1111tlrr (by decide +kernel) c1111tlrl_closed c1111tlrr_closed
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trll.values = true := by
  decide +kernel
theorem c1111trlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trlr.values = true := by
  decide +kernel
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491710989886) c1111trll c1111trlr (by decide +kernel) c1111trll_closed c1111trlr_closed
theorem c1111trrl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trrl.values = true := by
  decide +kernel
theorem c1111trrr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trrr.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757440456038) c1111trrl c1111trrr (by decide +kernel) c1111trrl_closed c1111trrr_closed
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755412502102) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755494579633) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 459517577
noncomputable def c1112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe78795a5f6000e3300000003281000187a0a0405d8e788bc00000000600aa38000180628e00006028cd80038cc
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f46000050ea3140000e08002800050e6518000143a97a0e78bb1a314000e67405a0e78bb1a32839e2ec40550000382
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817028509) c1112tll c1112tlr
noncomputable def c1112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19460071a6e652e01cf78af4b8073de22d1801c69b8b460073de2a328000d91a97a0003646016839e1918b4b8073de2
noncomputable def c1112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f460073c2b000a01cf0acb460073c2b651801cf0ac002cf11a6e2d2e01c69b994b8071a6ebd2e01c69b80004f0f403
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3248606354030) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753991074) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7800e73c3c0018000), (unpackWindows 13 3 5 0x5e97652e5a5e97a519401697a31946168ca31402a80028000), c1112t⟩
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tll.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlr.values = true := by
  decide +kernel
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817028509) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trl.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trr.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3248606354030) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753991074) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 523517237
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c700f1303c4c00c000c30030cc0c030cc
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c3c38cf0e0cf0f300e00fcb03f20c0380f0e
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 523517337
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff303ccc0cf300f0ccffc0030c0c3333cf0cfcc330f0cf0c00030cc0c00c30cccc333f0
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc303c3833c30c03803f203fc83c0e30cc8c032330c8c3fd303f4ccfd33ff4cf32
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 523517357
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf43fcc0f33033cc003c433f00ffc030f0000c330300f3c030cc
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc30c0380f0e0330c0f3200fc8c03200ff40ffd00cc80ff2
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 523517377
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd03ff400f10cf303fcc003f43ff00c0333030000c030300cfc030cc
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc300c380f0e00f0c0ff20003800f2300c80f3200fc8300e
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 523517477
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f03f4c032f00c800f1c03c430fc000c33030cc3f0c0fd
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c33cf0c3f0ecfc3833c3c3c38cf0e0c038f00e03c3bcf0e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 523517557
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd0cff03ffc003c43ff0000c330300cfc030fc
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c0380f0e0cf0c03f203ff4c03203cc80ff2
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 523517577
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd000c800fd0fff000f1303f43ff00c3f33030000c030300cfc033fc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc300f380fce00f0c300e03c380ff203cc803f20003800ce
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 1867517217
noncomputable def c1120tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x5957d58071939a560005a06958071981a5601c643355380000000c0081c00030000a0cd54e0058e69580
noncomputable def c1120tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2570d55f650007d59565170d55f6589c3557d94000d55129000003140452000cd1d4880033474001a56559
noncomputable def c1120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 121959339392) c1120tlll c1120tllr
noncomputable def c1120tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c4800080e1480001c09220000702005000203a271f55f6589c6957d96571a55f6545c7d57d96571f55f65
noncomputable def c1120tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x72255f7159c8a069c5602581a7159c88e69c5689c00348d8044335c567220cd7158094e69c56
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74893546038) c1120tlrl c1120tlrr
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74921107301) c1120tll c1120tlr
noncomputable def c1120trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2271a5627e95c7e065aa270d5627e95c35589fa571a8196a89c34e65aa570d3996a89c6a065aa271f8196a
noncomputable def c1120trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x45c34e692c001a816470007e0591c014334e2389c7d589fa571f5627e00034e285dc48334e23
noncomputable def c1120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160820454014) c1120trll c1120trlr
noncomputable def c1120trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c8957e07372281a81cc09606a07301155f81cc094e6a07395c34e692c044e6a07372239a81cc04606a073
noncomputable def c1120trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x7e05a5e571f81a8b0006a05a5d171f81a8b45c6a06a2e271a81a8b95c6a06a2e271f81a8b
noncomputable def c1120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2505564275) c1120trrl c1120trrr
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 147921803851) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2505563222) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7e06a055f81a39a7d569535534e0cd003000), (unpackWindows 11 2 6 0x2572295c89c45c712011488148005000), c1120t⟩
theorem c1120tlll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlll.values = true := by
  decide +kernel
theorem c1120tllr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tllr.values = true := by
  decide +kernel
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 121959339392) c1120tlll c1120tllr (by decide +kernel) c1120tlll_closed c1120tllr_closed
theorem c1120tlrl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlrl.values = true := by
  decide +kernel
theorem c1120tlrr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlrr.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74893546038) c1120tlrl c1120tlrr (by decide +kernel) c1120tlrl_closed c1120tlrr_closed
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74921107301) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trll.values = true := by
  decide +kernel
theorem c1120trlr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trlr.values = true := by
  decide +kernel
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160820454014) c1120trll c1120trlr (by decide +kernel) c1120trll_closed c1120trlr_closed
theorem c1120trrl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trrl.values = true := by
  decide +kernel
theorem c1120trrr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trrr.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2505564275) c1120trrl c1120trrr (by decide +kernel) c1120trrl_closed c1120trrr_closed
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 147921803851) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2505563222) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 8267517217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdccfc33ff0003c73c30000c33030030c33f30
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03833c30ff0ccf3233ff4c032330c8300e
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 10827517217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f4cffd003c4c0fd033f73f30ccfc33c30000c330300fcc33ff0
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f0f03c0c03c30cf0c3c0e0000ccf32030c8cc320c0380c03
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 14667517217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f40ffdcffc000f1303f433f0ccfc33c30000c33030cfcc03ff0
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f3f03c0c33c303f0c3c0e0000ccf32300c8cc320c0380c03
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 715517237
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3303b0fdc0c83f3c3c7ccc03c700c00c0c3033300fd
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 715517277
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0ec0cb00e0fcf0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 715517337
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c330fccc0cc333ff0030303f0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30c038c33233cc83c0e300c8c3fd33ff4c0fd3ff3000f1333f4cc32
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 715517377
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccf0e0fcf3f3303830ec3c800ec03b30e
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 715517477
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f03b03230383f303f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 715517537
noncomputable def c1129tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b80037c452ae000df12a850df99a8429437e66a14a50df99a80000fcb46000000df969400000000600a838000180520e0000600a850df99a8
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a14fcceaa40543f33aa94550fcceaa55543f33aa90001968ca04054000389d429401bf3714a5006fcdc0000000ca054a4000389d
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671546588) c1129tll c1129tlr
noncomputable def c1129trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa14000d4f94a5000040e000afcb50380540df953652900000e08002800040e4294fcceaa54a53f33aa901500000e090a5000040e
noncomputable def c1129trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x529401c6e8ca85006f566000a01c6e8d0a50071ba352aa37e5139154006f5662a2a37e513aa8a8df944e42aa37e5139554006f566
noncomputable def c1129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803491646) c1129trl c1129trr
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2921986210473) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf900defcb40018000), (unpackWindows 14 3 5 0x14aaa155aa2a54554a5214aaa14542955422a8529002a00028000), c1129t⟩
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tll.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tlr.values = true := by
  decide +kernel
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671546588) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129trl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trl.values = true := by
  decide +kernel
theorem c1129trr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trr.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803491646) c1129trl c1129trr (by decide +kernel) c1129trl_closed c1129trr_closed
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2921986210473) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 715517577
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f383f3cfcc3ce30380cec33b3ce
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 4619517217
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f4032c3c40fd00c0c3003c70fd
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fcc3cfcf3c3f330380cec33b3f3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 5899517217
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40f1c3c7c3000c0c3030c40fd
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 17419517217
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032c038cfdf3f4032c3c40fd00c0c3003c70fd
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff3333bcce0fcfff3
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 18699517217
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40f1c3c7c3000c0c30f0c40fd
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 22539517217
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbffd00cb3fd33f7cfd0ff4ffd
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef3383cecf3b0cec038c0e0338cce
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 843517217
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcce3038cce0fcf032c3f4032c3c403030c00f103f700e
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 3467517217
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c8cfd03f70fdf3f40f1c3c7c3000c0c30c0c703d
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 4747517217
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f330383f33fcf032c3f4032c3c403030c00f103f700e
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 16267517217
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfccc0e0fccff3c3f7c3d03f40f100c0c30c3c7032
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 17547517217
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcfc0e0fccff3c0c80fdc3f40f100c0c30c3c4c0e
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 22667517217
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b032003bffd0ff73fd3ff4032
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf38fceff3bcce033b0ce33383ce
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 23947517217
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038032c0c800ec3c40fd00c0c3003c70fd
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffcfccff333fcfcec3383cecf383f3
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1143M : Machine 4 := unpackMachine4 1035517237
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0cfcc00f1303f4c0320033003cc000c33030000300fcc
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1035517257
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281469c38de6e0a8d0e379b8aa3438de6e0000472b18000000000600a838000180720e00006000000e37614
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x355446f3ae9001801c737405446f3ae945511bceba4a8d46f3ab90150000e275ce4000389dd390000e276a8d46f3ab9
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106312321) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a8d0003746000b1cad0380540e39d2e469c000dd1b4e7000040e73900000e0b4e40000382000a00010391a7000040e
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe395b3000a01c6e8f4e70071ba3469c01c6e8f5540071d5eaa2a38dd1391aa8e3744e455001c7578a8d0071766
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724387984462) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71c8e3700e31cac0018000), (unpackWindows 14 3 5 0x2a8d151a46ab5454a8aa34ed39daaa115469c8739002a00028000), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106312321) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724387984462) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1035517277
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x53eb19d901500000e091343eb19d90150000de76cc4000379d54d0fac676668b0df58b002ac37d62c1883800018000000000600a838000180000037d54500000003281
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1166006faa3559801bea8c005006fb5644d001bed59534006fb56000a01bea8c0ab000363e9a2637d5119566000040e000a0001039166000040e9a2c000d8f80a98df5446
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076270326658) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bea01bc0018000), (unpackWindows 13 3 5 0x1569a2c054e689aacc459800295342268b31002a00028000), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076270326658) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 1035517337
noncomputable def c1146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29428365f6d40000566059b2800528366058f0014a3598163c00001b4c90c00000065f403000000000000c0052870000030050a1c00000c0000000d97d014
noncomputable def c1146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1428f00364d8074a88d65f6d40528f0036607c14a3d935981f2250a3597db5014a88365f6d41d2a20d97db5029428d65f6d4052a23597db50
noncomputable def c1146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 603675061377872) c1146tlll c1146tllr
noncomputable def c1146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29428364d64f6250a0000d91d50a5197db74a4a89465f6dd2900002059b4c54014a0000d91d000000003140400004c90c50100001f4031404a50a0000d91d
noncomputable def c1146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x500000a0e0052800001c08a50a000007028942800001c08a74a65f6dd8929428d64d64f6250a3593593d0052997db7625474a65f6dd89
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 603675061082429) c1146tlrl c1146tlrr
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354658616233344) c1146tll c1146tlr
noncomputable def c1146trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x528d65f3d09429464d64a362a251935928d8014a0d97cf420052966d38899429400364a362a2500000283800056d324a0e0001597d02838a89400364a36
noncomputable def c1146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa50a3593546629428364d519a250a0d93546674a88364d519a250a0000d4668942836603d6a250a35980f5a2942800035199d2a20000d466
noncomputable def c1146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90857909179470) c1146trll c1146trlr
noncomputable def c1146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89474d65f29b8529d3597ca6e74a74d65f29b8a51d3597ca6e74a74365f29b8a51d0d97ca6e74a88d64d5198a89466058a6e14a74365f29ba251d0d97ca6e
noncomputable def c1146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa89464d65f2b50a5000d97caca89400365f2b50a5193597cac000059b4c90351d2800d989f8a74a64d6627e51d29935989f8000500365f2b
noncomputable def c1146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183936272982654) c1146trrl c1146trrr
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 603675732169830) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354678399306254) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xd6600d980d65f0d97e059b64d6400d96605966d365f40d64d0d935b4c90000c0000), (unpackWindows 15 3 6 0x1d2a214a8a251d29475d29d14a74a89450a51474a29d2a250a29428014a000140000), c1146t⟩
theorem c1146tlll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlll.values = true := by
  decide +kernel
theorem c1146tllr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tllr.values = true := by
  decide +kernel
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 603675061377872) c1146tlll c1146tllr (by decide +kernel) c1146tlll_closed c1146tllr_closed
theorem c1146tlrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrl.values = true := by
  decide +kernel
theorem c1146tlrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrr.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 603675061082429) c1146tlrl c1146tlrr (by decide +kernel) c1146tlrl_closed c1146tlrr_closed
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354658616233344) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trll.values = true := by
  decide +kernel
theorem c1146trlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trlr.values = true := by
  decide +kernel
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90857909179470) c1146trll c1146trlr (by decide +kernel) c1146trll_closed c1146trlr_closed
theorem c1146trrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrl.values = true := by
  decide +kernel
theorem c1146trrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrr.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183936272982654) c1146trrl c1146trrr (by decide +kernel) c1146trrl_closed c1146trrr_closed
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 603675732169830) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354678399306254) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 1035517377
noncomputable def c1147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ead0e79ac0000e39e5ae0aad0e79ac082b439e6b00000366918000000000600aa38000180828e00006000000e79714
noncomputable def c1147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0b5054f35be955d53cd6fa40004f2d99d0001348ca04055000399dd414000e6740554f35be9
noncomputable def c1147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1147tll c1147tlr
noncomputable def c1147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab4000e1395a80e7953682b4000e138002b66950e00013cb8e08002800050e56a0000143805565b3d26
noncomputable def c1147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a001cf2ac00065b3483000a01cf2af5050073d662aae39e555a0ab8e79556baae39e55595750073d66
noncomputable def c1147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733717125198) c1147trl c1147trr
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643474445186) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39e72d980739e5ad9a40018000), (unpackWindows 12 3 5 0xbab50568aad5d5782ae555d5a82aead41402a80028000), c1147t⟩
theorem c1147tll_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tll.values = true := by
  decide +kernel
theorem c1147tlr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlr.values = true := by
  decide +kernel
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1147tll c1147tlr (by decide +kernel) c1147tll_closed c1147tlr_closed
theorem c1147trl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trl.values = true := by
  decide +kernel
theorem c1147trr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trr.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733717125198) c1147trl c1147trr (by decide +kernel) c1147trl_closed c1147trr_closed
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643474445186) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 1035517477
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5beb19d901500000e091343eb19d90150000de76cc4000379d5cd0fac676668b0df58b002ec37d62c1883800018000000000600a838000180000037d56500000003281
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1166006faa35d9801bea8c005806fb5644d001bed59734006fb56000a01bea8c0bb000363e9a2637d5119766000040e000a0001039166000040e9a2c000d8f80b98df5446
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076270326658) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bea01bc0018000), (unpackWindows 13 3 5 0x1769a2c05ce689aecc4598002d7342268b31002a00028000), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076270326658) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1035517537
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54000038255511bceb84a8546f3ae1c390000e2740005da32810150000e27515446f3ae142b038de6e00000e37694aa3038de6e1c83800018000000000600a83800018000011bb46000000003281
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15870071ba3000a01c6e8d1870071ba3555001c71790aa8e3744e455001c7178a850071c5e42b0000dd180540e37536aa30000dd19587000040e000a0001039187000040e000b1bb503aa8a8e3744e
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3359738168194) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3700e31bb40018000), (unpackWindows 13 3 5 0x2158aa308556a8aab0e461c542955422a8c39002a00028000), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3359738168194) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 1035517557
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1551bceb84054000038245511bceb84054000389dc390000e27555446f3ae10000000ca06a8c0e379b82ab038de6e1c83800018000000000600a838000180000038dda5000046ed281
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x461c01c6e8d5870071ba3015401c71791540071c5e555001c71780028071ba3aa2a38dd13aa8c00037462ab0000dd19587000040e000a0001039187000040e000a38dd4d8aaa8e3744e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3359738168194) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 13 3 5 0x1558aa305556a8aab0e461c02a955422a8c39002a00028000), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3359738168194) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1035517577
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3904000038205193ddf3c4054000038246513ddf3c4054000399de410000e6759944f77cf1a33839eef000038e7b5bcca3839eef02083800018000000000600a838000180000039ede500000003281
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19c80073da3000a01cf68d1c80073da3665001cf9ba8cc8e7b45e465001cf9b81460073e6ea338000e13800a0e7b62eca38000e1399c8000040e000a00010391c8000040e00013dae87b28c8e7b45e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83293058) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf601cc0018000), (unpackWindows 14 3 5 0x28ce651ca333946400a339047200a319942328e41002a00028000), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83293058) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1035517597
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab439e6b02ead0e79ac0d33439e6b0000065e918000000000600aa38000180828e00006000000e79794
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4140000e095a64f35be901540000e095754f35be90154000e677505000399d01553cd6fa59754f35be9
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aae39e555aead000384ed334000e1380554f2fd2656a000014399a8000050e000b97a5438aad0e7963e
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66a001cf2ac0028073cab56a001cf2ad5a60073d66d32e39e55595750073d6665d401cf5980004f2f483
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207147787606) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73c80739e5f97a40018000), (unpackWindows 15 3 5 0x1a66aead155ad32f755caabb35056a0ad319752aead41402a80028000), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207147787606) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1099517217
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb3940000e08002800050eb4ec38d66e405b0e359b9b3ac38d66e405500003820154000e27400055a9281000038d5a55ca3800018000000000600aa380001800000000ca06ce5000389d
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x759c01c6aae7670071aab000a01c6aae7698071b5600011ab520cb670071aab2da601c6d5ad3b00037462d9c01c6d5805b0e357369d9c0001438002c6adb26b3ac000dd19d698071b56
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2020513678606) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3500e31ab40018000), (unpackWindows 13 3 5 0x5a76b3ac02da769bad32da73b39d6716ceb39402a80028000), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2020513678606) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1163517237
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c00c0c3000300cc
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40f1cf30fccff330f1
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1154tll c1154tlr
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcffcecf38fce0fcf0ce30380ceffc83f2cfc8ff200383ce
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1163517257
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb0320fcb3fd03f70fd00cb0f1ff300f1f33003030c0ccc3f3303d
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cffce33cc3f3cf3b0ce0f38c0effc800e0338fce
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1163517277
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f200c80fdc3f703203c4fccff30ccc00c0c30f3330f1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f30f380cec33b00effc800e303b3ce
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1163517337
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc33cf00cfc330f0cfcc030f00f3c33330cf0c03330030c000300c0c330300f0c03f30
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd0ff3000f10f3303f0c0c33033cc0cc303c0c00c30300ccffc0000c030300f0c
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c8cf32003c8c332330c8033203cc8c03233ff4003230ff40cfd333f403fd03ff40c32
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff303f380cce00f3803f303c383c0e00c38300e03fc8000e0303800ce
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1163517357
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc033f0ccfc03cf00c3c330f0cf3c03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f400fd303f4033d000f40c3d03cf43fcc0f33033cc0fc30300c0f030330c0c33000f1
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc80cf200fc8cf3230cc80f32003c8cc32300c80c3233ff403fd30ff40ffd000c80332
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff3033cc0fce003cc03f3033380f0e003383c0e0c0380c0e00c3803ce
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 1163517377
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f2c3f70f103f4032ff33ccc3f30c0c00c0c3033300f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cf380ce0f383f3cc38c0e0c3800ecfc8ff2c038f0e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1163517477
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f200c80fdc3f703203c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3b3ce3f383f3f3380cec338c0e003b00ef0383ce
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1163517537
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64fb1af8033c39f63914ac8073eec67b201cfbb2e854fb1aa800000000600a838000180720e00006010a50e7d8e4
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x53900000e080007635bb101500000e081747635ba90150000e6754e4000399df390000e6751747635ba9
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45d039f55180cf0e7bcba05d039f55180000e7b616000a00010394a7000040e679c00010390a50e7bcba
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x679c01cf68c0028073da3529c01cf68c0060073f6e033c000dd3800bcfb1456ba2f3ec515ae850073576
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803492174) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4184371889026) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7d00e73ec40018000), (unpackWindows 15 3 5 0x67ae8b8017679ca538006214aba148ba017479c8539002a00028000), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803492174) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4184371889026) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 1163517557
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800fd303f40ffd0cff03ffc000c03030cc0c000f1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303f3803f30cfcc00ce03fc8000e0c03803ce
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 1163517577
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c40fdc3f4ffcfff0cfc00c0c30f3f00f1
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3cf38fce0fcc0cec33800ecfc8ff230383ce
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 5067517217
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0fd00cb0f100c0c3003c40fd
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f330380ce0f3b3f3
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 11467517217
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff40f1c3c40fdf3c0ff000c0c3033c3ff0
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff3ccc8f323ff70320cc8c0e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 17867517217
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038032c0c800ec3c40fd00c0c3003c70fd
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ffcf38fcec338cce0f383f3
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 21707517217
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9498000103a926000040e93100000e0a4c4000379d01500000e08002800040e0001158ca04000462b1800000000ca05883800018000000000600a8380001800000f8ac600054000379d
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25290df1946a4a437c6519149006f94694a401be51a929006f9462a2801be51a529000363ea4a4000d8f80543e31a2e000b18ad0380540df1a2e015118c68b9149000363e
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736277518) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2806f8a3949801be28c0000df1597452518c6518a8a4631946000118c565ca8a3e3194694a518c651a9293e319462a2837c651a5293e319464524f8c651a9294631946
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8a46318cb015118c634e92946318cb2a28f8c632e52946318cb452518c632e5293e318cba4a4f8c632e9290df18b3000b18c628e5290df18b3452437c62cd1493e318cb
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2827699550371) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187841513798) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62f8c46f8806f8c56f8ac0018000), (unpackWindows 10 3 5 0xa8a2292a4a5294a9264a4c931002a00028000), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736277518) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2827699550371) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187841513798) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 22987517217
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38032c0c8ffdc3f43fdcff7ffd
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38cce30380cec33bcce
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 395845297
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300cc0ef3c7032f0380f1c3c400c00c3030c030cf1
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 395909337
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030c30c3000f10f0c0c00c000c03030030c0cc0c
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30f3c03ccc0c30c30c0383c0e330c8033230ccb3003
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 395917337
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd33030c30c003c43c30000c03030030c0c00c
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3cf00c0303ccc0c3c0e330c8c3320c03b3003
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 395973337
noncomputable def c1172tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82aefabeaa20a83eafaa8baa0fabeaa0aabbeafaa801540022470002beafaa8000000006000003eaf18000012abc600aa83eafaa8
noncomputable def c1172tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82a00c4aaa2eabcaafaa8000a044aaa0aa80312aa8baa12abeaa0aabcaafaa8000b2abeaa0aa84aafaa882a12abeaa20abcaafaa8
noncomputable def c1172tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207198341800) c1172tlll c1172tllr
noncomputable def c1172tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15557d6f0400055e3281000157d5e540002255795541400624d157500189342aae0c4aaa20ab8312aa8baae0c4aaa00000003281
noncomputable def c1172tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x150562557dd541557d5f7557555f57dd01558955f755756255bc155d557d6f040556255bc154158956f0405555f57dd
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444541324225) c1172tlrl c1172tlrr
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206196308648) c1172tll c1172tlr
noncomputable def c1172trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55d489560f957555f583e015489560f9505225583e000b2abd43805555f583e01540000e08002800050e000afabd43950555f583e
noncomputable def c1172trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaabbeaf5562aa0fabd55a0a83eaf556baa0fabd55950500186ca541589560f9575625583e54140021b2957500186ca
noncomputable def c1172trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22920124478) c1172trll c1172trlr
noncomputable def c1172trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa0044955aeabcaaf5562aa0044955a0a80112556baa12abd558aabcaaf556baaefabd558aa84aaf55682a12abd55a0abcaaf556
noncomputable def c1172trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea68000c632a8e000100e0a68000c23829a000318e0ab831255682a00c4955aea803125562aae0c4955aeab8312556
noncomputable def c1172trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732295144790) c1172trrl c1172trrr
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125666134) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474619070429) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc625544ab57d41890112955efabc0040000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c1172t⟩
theorem c1172tlll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlll.values = true := by
  decide +kernel
theorem c1172tllr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tllr.values = true := by
  decide +kernel
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207198341800) c1172tlll c1172tllr (by decide +kernel) c1172tlll_closed c1172tllr_closed
theorem c1172tlrl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlrl.values = true := by
  decide +kernel
theorem c1172tlrr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlrr.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444541324225) c1172tlrl c1172tlrr (by decide +kernel) c1172tlrl_closed c1172tlrr_closed
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206196308648) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trll.values = true := by
  decide +kernel
theorem c1172trlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trlr.values = true := by
  decide +kernel
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22920124478) c1172trll c1172trlr (by decide +kernel) c1172trll_closed c1172trlr_closed
theorem c1172trrl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trrl.values = true := by
  decide +kernel
theorem c1172trrr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trrr.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732295144790) c1172trrl c1172trrr (by decide +kernel) c1172trrl_closed c1172trrr_closed
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125666134) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474619070429) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 395981337
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0300f1c3c7c3000c303030c000c
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7ff10fc73f13fc40fd
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e003b00e3038032cff4ffdfff7032
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cfceff383cec338ccef33b3ce
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 395893357
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400310c0c4300c000c0000c30030f00c
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00f30033c00cf0320c034c0320c0c8300e
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 395981357
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c703130c7c313033c0c00c000cc030031
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d30f7c3d3fc7ff1f3c43f1cfc403d
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b03230cbc323ff7ffdf3f43fdcff4032
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3ce3f3bfce333bccef0380cec3383ce
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 395845397
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030c03800030c00c00f1000c0000c30030c032
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 395917437
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c03f30cfcc330f0cf0c03330000c33030030c33330
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd33cf000f130334cc3ccffc0c03c030f0c33c
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300333cc8300e0f038cc3230f34cfcd300c8c332
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3cc30f3cc3ccf0c3f0300c0c3303ccc0f3f03
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 395973437
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c33f3ff000f303c0fc33f000c0c30f0c0ff0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3ce3f3bfce333bcce30380cec3383ce
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 395981437
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703c00c0c3000f00f1
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033038ccef33b03203f70fd00cb00e
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 395853537
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc43fcc0f00fcc3f33fc
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038fcdffc43cdcf37fcd
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cf38fceff3bcce033b0ce33383ce
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 395861537
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1fff003103c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323f37fcd00cb0cd0f3400d3fc7ff103373cd
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cf38fceff38ccef3380cec038c0ec3383ce
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 395869537
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf000f30f000c00f033c303c
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce300f0ce30380ce333b032003bfcdcf34fcd00cb00e
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 395917537
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd330f0cf3c003c43cf0000c00c300c3c0c03c
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cf00c0f03cfc0c3c0e330c8cf320c03b3003
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 395933537
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff00f1c3c73fc33f3cfc0ff0ffc
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038032c0c800ecff4ffd3fc7ff10ff7ffd
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cf38fceff3bcce033b0ce33383ce
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 395941537
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1fff3c3103c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc323ff7ffd00cbcfd0ff7c3d3fc7ff133f73fd
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cf38fceff38ccef3380cec038c0ec3383ce
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 395949537
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf000f30f000c00f033c303c
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce300f00e3038ccefff40320ff73fd3ff7032
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 395973537
noncomputable def c1187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcc0f03fccff3ffc
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1187tll c1187tlr
noncomputable def c1187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdffc43fdcff7ffd
noncomputable def c1187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cf38fceff3bcce033b0ce33383ce
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tll.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tlr.values = true := by
  decide +kernel
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187trl.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187trr.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 395981537
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c0f3cf000f30f000c00f033c00f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc033f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 395845557
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e300fcf1c0c8c0e03c70f100c003cc0f0cf1
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 11915845577
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3c03c0003cc00c000f300c830f2000c0c03c003c4300e
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1191M : Machine 4 := unpackMachine4 24715845577
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3b300333fc80cf230fc8300e300c800f1033c4c03c000c00f3003cf030f2
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfffcfffcc3ffcf3fc03ffccffc30ffcc3fcf03f03f0c3fc30fcfc0cff
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 2955845597
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19976a748dc565c89d237199722748dc565da9d23700006a74894000000006000005228180000089d2250055000899c
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382665c044ef455974753bd1665d1d4ef440004503281015548ea791d76523a9e40000000ca055970113bd1
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024540244452) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e9140375d93a473a8aa38000403bb32000100f2eb800864e000b48a1439d760000ca201553a4728b2ebd23a64e
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eccea747472ab289d1d1eecca2747472ab3a9d1d1caacce91d3b000b1d4e8af2eb8113a33cbaf1d4e8ceeccce91d3b
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672217643) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x523ad4e889d23a981139d2348a00040000), (unpackWindows 9 3 5 0x5d992ab3975d9972b2e75d802a80028000), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024540244452) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672217643) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 4235845597
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c80cf1300c8c0f200cf0c33c000c00330300f000f1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0f30f3cc3cc03f30c30cc3b30030c30c0cc3
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 8075845597
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2333c8cc32033c4c03230cc8033c30cf0c03c000c00330330f000f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0fccc3f3cc30330c3cc3cc03f33030c30f30030f038330ecf00f30c3
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 11915845597
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf038ccf20c038c332300c8cc32303c800f100cf0c33c300f0003000cc0003c330f00cf1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330f3303f3c0f3003c3cc3cf30f300fcc30c00c30c30f3c030c00f3003ccc0c0cc3
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 17035845597
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1fccf000f1cccf3c33c0ccf0f33c00cf0f03cfc0f0c03c000c00330f00f0c33c
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bf00eff3cbccf23f3c8300efc3cbc0f23c3cbf032f00c8f032303c8ccf2
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30ffcc30f30ff0c30330f3cc3cc30ff0030c30ff30eccc38f30ecc00cf0c3
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff0f3fcccfff33ff3cfffc3ff30ff3c3fff33ffc0ff333f0c3fc0cff
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 18315845597
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc38ccf20c038c032003c40cf1303c8333c00cf0c33c0c0f0003000cc0c03ccc0f3333c
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333fcc0ff033ff333fcc0fc333f003fcfcc30f30f3cc33c30cf0030c30f30c30330c303f
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 20875845597
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f2303c8ccf2033c4cffc003c4c032333f00f3c303f0c03c000c0033000cf0c3fc
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffcf3ff33ffcfcff303fcccff30ff0cf0c30c30330c3f0e0c038330ecc00c3fc3
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 23435845597
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040003d0328154b800223b152e2238ac8e4b888e2b2392e00088ec95d488e2b200552238ac82dd488e2b2000022387940000000060000061e818001540022272f752238ac8
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54b8000368b92e0000da2000a000143a5c94715bf101540000e08002e1e850e2aa51c56fc657bc715ba9bdef1c56ea792bc715ba9016f1c56ea552bc715ba92def1c56ea6ea94715bf1
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745626537) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54b80447788b75010d96e95d4044778af7ba2385562dd4044778af750111de22dee88e155952ba238556e4ae88e1558aa92238e36baa400238da5c90008e36016e88e155a57ba238556
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaa404471ce5c90111c7397360021b1caada2386bfbab60021b1caa90111c7300011c3d00caa380004039736000100f92e010d96ebdd404365b952e010d96e01551c365b80028111c2b
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574028691822) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22891527586) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x111c01118e1f87a00040000), (unpackWindows 17 3 5 0x725c54b97bde57b96f7e4aea95c05bcb92baa4554af754aea2dd402a80028000), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745626537) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574028691822) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22891527586) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 24715845597
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0e0c038330e30fc8c0f2333c8cff2033c40f3c003c4c03c000c0033000cf0c032
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33c30c30c0cc30ff0cc0ff
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 4299893217
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400f1033c4c00d00cc03330000c03030cc0c33330
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c330ecc00f300f303c8ccf203334cccd300c8300e
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 9419893217
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc03c300e300c8c0f20cc380cf1300340330000c03030003c400cd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 11979893217
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03f30033003c330e303c8300e0c00c00cd00034c00d003c400300c0c00330033c4c032
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 22219893217
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd033c4c00d003343330000c0303000cc000f1
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f0cc3b3003cc0fcccf233334c032303c8300e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 23499893217
noncomputable def c1205tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aa8ebbafc32ac8352ba8a7320d4aea00028112ba8cab32bbaea29cccaeeba82ab20d4aea0002caeeba8cab2ebbaea29ccbaeeba8000aebbaea000000001800000ebb86000004aee1802ab2ebbaea0aaccaeeba8
noncomputable def c1205tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154e001a9455654006a517995001a9450000895dc540005dc32810001775dc54055000891da7280d4afc0aaa0352bf0caa80d4afc32aa4aeebf0a728ebbafc0aaa4aeebf0a7292bbafc00000003281
noncomputable def c1205tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481669659632) c1205tlll c1205tllr
noncomputable def c1205tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x155a95dd9554e5dd7765e539775dd955955dd7765e539a95f3440555dd7765e655775dd979956a57cd10155a95f3455956a57cd15539775f3440555dd7cd15655775f3479955dd7cd1e539775f34554e6a57cd1
noncomputable def c1205tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32aa0112e36a7292bbb8d8aaa0112e362aa92bbb8db2aa3aeee36a728ebbb8db2aa4aeee36000b2bb9438002800050e000aebb943b94e6a57765e655a95dd9554e6a5776501540000e08aaa3aeee36
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483217401701) c1205tlrl c1205tlrr
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3937948248389) c1205tll c1205tlr
noncomputable def c1205trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe655a95e2e80556a578ba5655a95e2e954e22578ba5654895e2eb99522578bae538895e2eb94e5dd78bae655775e2e954e5dd78ba0155775e2e8aaa0352e36caa80d4b8da9ca0352e365655775e2e805522578ba
noncomputable def c1205trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154e6a4da465655a93691b9956a4da46e538893691b995224da46553889369180556a4da460154893691954e5dcda46e53977369195955dcda46e539a95e2e80555dcda46e6557736919595224da46
noncomputable def c1205trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1464158484666) c1205trll c1205trlr
noncomputable def c1205trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29cc835255e2ab20d4957b2ac835255ecab32bb957a9ccbaee55e2ab32bb957a9cccaee55e2ab2ebb957954e001a8cae538006a329595001a8ca5538002232b94e00088cae654006a32b2acbaee55e
noncomputable def c1205trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29c88000d6ba7220d49b7f2a88000d6b2aa20d49b7f2a881126dfa7220449b7f2a883526dfa7232bb9b7caa8caee6dfcaa32bb9b7f2a8baee6dfa722000348caa8baee6dfa722ebb9b7caa881126df
noncomputable def c1205trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083965443) c1205trrl c1205trrr
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3938059606598) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2871723634230) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xd6a5744af775c1a9011295dcebb80040000), (unpackWindows 13 3 5 0x729c55394e672ac9559a7299550aaa732a565402a80028000), c1205t⟩
theorem c1205tlll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlll.values = true := by
  decide +kernel
theorem c1205tllr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tllr.values = true := by
  decide +kernel
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481669659632) c1205tlll c1205tllr (by decide +kernel) c1205tlll_closed c1205tllr_closed
theorem c1205tlrl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlrl.values = true := by
  decide +kernel
theorem c1205tlrr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlrr.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483217401701) c1205tlrl c1205tlrr (by decide +kernel) c1205tlrl_closed c1205tlrr_closed
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3937948248389) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trll.values = true := by
  decide +kernel
theorem c1205trlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trlr.values = true := by
  decide +kernel
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1464158484666) c1205trll c1205trlr (by decide +kernel) c1205trll_closed c1205trlr_closed
theorem c1205trrl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trrl.values = true := by
  decide +kernel
theorem c1205trrr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trrr.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083965443) c1205trrl c1205trrr (by decide +kernel) c1205trrl_closed c1205trrr_closed
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3938059606598) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2871723634230) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 24779893217
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c340cf130034cc0d0f0c00330000c03030030c000f1
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff233cc8c0f230fc8cc3233c3400cd300c8c332
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f3f03cc30c33c3cc00f3c030f038330e0fc3b3303
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff30fff33ff33ffcc0ffcff0f303fcf0ff30ff
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0x3300), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 8139917217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00c000f0c00c300e0000f3003300c8c00d0c03400f1000c00031000343032
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 14539917217
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd30034300d0cc340c31003c43330000c03030000c4000d
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f00c0cf0c33f30c3003cc00c300e0c0c833320000cf003
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 459933537
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00cb0320ff73fdc0f40fdc3f4ffd
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3ce3f3bfce333bcce30380cec3383ce
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 459973217
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1368ca05d5501119b8ad5404466e00000003281015404466e14e501119b800000000600000466d180000a04466a0b5501119b8
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a88ceaa54eaa233aa92d6a88ceaa5d5aa233aa9729c88ceaa6aa72233aa901540022274002a233aa92a9c88ceaa405aa233aa9
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35862165) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d540021d1aaa70000ba2015488cdcd94e50008746000a0001438002c66d50e729c0022376aa700088dd01540000e09ca70000ba2
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14eb8000403756a044553ab5a811154e2a8e000100d4ea811154ead540021d18aa7011154e016a0445538b5a811154e
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015681873734) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732023523549) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2233022319b40040000), (unpackWindows 15 3 5 0x15ad5d5a96b553aa02d6aa7394e2a9d5aa9d5516aa539402a80028000), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35862165) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015681873734) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732023523549) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 459981217
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e300f03dc0c8c0e33c7cf100c00f1c3c403d
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 14539989217
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f3f4032c0c803dc0f40f100c3c30c3c4cfd
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300f0ce0f38c0ef3c800e033b3ce
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 8267869217
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0c00f100c303030c30f1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc0e300c00f003b00ef334032c0c8c0e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 8267877217
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003cc0e3337ccdc0cbc0e
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 8267909217
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8c032330c803320f0c000f1000c03030030c000cd
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030fccc0c30c30f03b3003cf00f30c3
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 8267917217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038cc3230cc8300e003c400cd000c030300f0c0c032
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30fcc30cc00f3303c0303cc00c0c03cf00f3303
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 8267949217
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c7c3000c303030c00f1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003cc0e33f7cfdc0cbc0e
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 8267973217
noncomputable def c1218tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaaad9b66a2aa7366d9a82aaad9b66a1caab66d9a8000ad9b66a0aa7366d9a800000000600000366d180000109b4601ca7366d9a8
noncomputable def c1218tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9c0b426a000281109a82a9c0b426a1ca702d09a82aab09b66a1caac26d9a82a9d09b66a1ca7426d9a8aa9d09b66a2aaac26d9a8
noncomputable def c1218tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740743592) c1218tlll c1218tllr
noncomputable def c1218tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155684eae40554db3ab9539536ceae55554db3ab90001368ca040004db369572aa0b426a2aaa82d09a80000000ca040002213695
noncomputable def c1218tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e5395684db555555a136d501540000e095554db36d55555684eae40554db36d5539536cdb540555a136d5
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435955706553) c1218tlrl c1218tlrr
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732965964200) c1218tll c1218tlr
noncomputable def c1218trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5555684dcd955522137360155684dcd94e55a13736555536cdcd80552213736000b09b54380554db3736539536cdcd94e52213736
noncomputable def c1218trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa7426d54e2aaad9b5539caab66d54eaaaad9b5539ca7366d54e5394005b3095550016cc22a9cd9b553aaa7366d54e
noncomputable def c1218trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861290178) c1218trll c1218trlr
noncomputable def c1218trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9c0b4153aaa7011054e2a9c0b41539ca702d054eaaab09b5538aa7011054eaa9d09b5538aaac26d54e72ab09b5539ca7011054e
noncomputable def c1218trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1555001686772b20002d6eaac8000b5b5394005a19c055000881f72aa0b4153aaaa82d054e2a8e000100dcac8000b23
noncomputable def c1218trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732965963086) c1218trrl c1218trrr
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969043723598) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728159502) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb5a13442736cc168011084dad9b40040000), (unpackWindows 11 3 5 0x15555caa9555aa9ce538aa72aaa539402a80028000), c1218t⟩
theorem c1218tlll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlll.values = true := by
  decide +kernel
theorem c1218tllr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tllr.values = true := by
  decide +kernel
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740743592) c1218tlll c1218tllr (by decide +kernel) c1218tlll_closed c1218tllr_closed
theorem c1218tlrl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlrl.values = true := by
  decide +kernel
theorem c1218tlrr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlrr.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435955706553) c1218tlrl c1218tlrr (by decide +kernel) c1218tlrl_closed c1218tlrr_closed
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732965964200) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trll.values = true := by
  decide +kernel
theorem c1218trlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trlr.values = true := by
  decide +kernel
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861290178) c1218trll c1218trlr (by decide +kernel) c1218trll_closed c1218trlr_closed
theorem c1218trrl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trrl.values = true := by
  decide +kernel
theorem c1218trrr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trrr.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732965963086) c1218trrl c1218trrr (by decide +kernel) c1218trrl_closed c1218trrr_closed
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969043723598) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728159502) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 8267981217
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff103f4cfd
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce303bc0e033800efff4032c0cb00e
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003cfcef3383cecf3bfce
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 8267997217
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038cc3233cc8300e003c400fd000c030300f0c0c032
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3f33c33003ccc0f03c0f3f03cc00c0c03cf00c03c3
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 14667901217
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x51ce281016f4def72005bef7bdc80000000ca0405b8f94dc80000000060331680001802aae000368005bf29bdc8
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbca6f97405c807ca450154006f974002837cca90001ca39c54000537c7150001bdf1c54b988003e35
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116974209) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa38000403000b4df22e8002ef7c8ba0172006e3c8002800050e000bbdef9740028f9476501540000e08002f28e8ba
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x163bdee5cc058f29b97301634dee5cc002ef72bc701623e524ec002f292bc7000b4dcaf1cb9880006ef
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817049503) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 758627933) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdf29be007cdef74def94d801b1f29ca380018000), (unpackWindows 5 3 5 0xb92e6202a80028000), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116974209) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817049503) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 758627933) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 14667973217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5394005f3155555f33ab90154005f3140555f33ab90001368ca040005f3369553957cceae6aa702f99a82a9c0be66a1ca702f99a872a20002e800000000180000199b4600aa88000ba0000a0be66a00000003281
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5394002227dca380004030154002227d5550017766aa9c00015794e500177662a8e000100eaaa82f954e2aaa0be5539caa82f954e01557ccdcd94e50000382000a0001438002e66d50e2a9c0be5539ca7000055e
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2f9002f7ccf3368000), (unpackWindows 11 3 5 0x15555caa9555aa9ce538aa72aaa539402a80028000), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 14667981217
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338c0300fcc0e00cb032c038cce
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 14667997217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc8c032330c80ffd303f4ccfd33ff73ff0ccfc03ff0cfcc00030cc0c33c300cfc000f1
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f03cff3fc303f0c3fc3300fc33c303c0f3f030300c3c0e0000f3003cf00f33c3
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 21067869217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffccec338cce300f00e303b032ff3403200380ce
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 21067877217
noncomputable def c1226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ff1c3c43f1cfc7ff1
noncomputable def c1226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1226tll c1226tlr
noncomputable def c1226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0ec0c800ec0380ce
noncomputable def c1226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce300f03f
noncomputable def c1226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1226trl c1226trr
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tll_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tll.values = true := by
  decide +kernel
theorem c1226tlr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tlr.values = true := by
  decide +kernel
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1226tll c1226tlr (by decide +kernel) c1226tll_closed c1226tlr_closed
theorem c1226trl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trl.values = true := by
  decide +kernel
theorem c1226trr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trr.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1226trl c1226trr (by decide +kernel) c1226trl_closed c1226trr_closed
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 21067917217
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038cc3233cc8300e003c403cd000c030f00f3c0c032
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fccf0cc03f330fc0f03cc00c0c03cf00f3f03
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 21067949217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43fd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef338c03c0cb00e3ff7ffd00c8c0e
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 21067973217
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050ead6a88ceaa4055000038253aa88ceaa400022336952a9c88ceaa5d5aa233aa90000000ca05d5501119e0ad54044678000281119a800000000600000466d180539404467800004da3281
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aac00088df0154002227dcac00088df2a8e000100dd5a811154ead6a044553958b80004032a9c0445539d550008c46ad540023118055223373672b00002e8aaac0000ba2539400231194ea811154e
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744936718) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2233022319b40040000), (unpackWindows 12 3 5 0xaab0e562b5abab553aa553ab553aaa539402a80028000), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744936718) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 21067981217
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdffc73f13fc43fdc3c7cf003c70f000c00f033c03f1
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 21067997217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e0000ccc3233cc8300e003c403fd000c030f00f3c0c032
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cff3fc3300fccc3fcfc0f33c30300f3c0303c0c0fc3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 22347845217
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc0ef038c0333c7cf100c00f1c3c7032
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 715853537
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1c3f03fccff30f1
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1233tll c1233tlr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038fcdf3343cdcf37fcd
noncomputable def c1233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trl.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trr.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 21195877217
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf37ff10fc73f13fc4ccd
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00e00cb0320038c0e
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcc33cf38fceff3b03f
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 715893237
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccc0e333b0323334032c0383f103c70f10c30030f0c00f0cc333f1
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 715893257
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccccdc0c8c0ecc300f100c3c300c330f1
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
