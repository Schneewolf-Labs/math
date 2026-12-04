import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1416M : Machine 4 := unpackMachine4 814609277
noncomputable def c1416tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x47997117112800011c4e478f192990037112811e6400dc44a192997117112864a640000283043c9003713100000000000c0091070000030064a1c00000c00000071181310
noncomputable def c1416tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf89945c457703e26577115dc0050f5dc3226c3e26400035dc0f8990dc457700043d170c89b0050f45c3226c00001c4604d40010f0dc3226c0143c370c89b0010f5dc3226c
noncomputable def c1416tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 78722459175500) c1416tlll c1416tllr
noncomputable def c1416tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x10f5d7711880143d75dc4620050f0d7711880043d15dc4620050f457711883e26575d75dc00004711711783e265c4575dc0f8990d75d7703e26515d75dc0010f0d771188
noncomputable def c1416tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x43db00370c4550f6c00dc3114010f0dc4e42500011771180f400145dc4603d3c91000037074a64a0000dc1d000000003100400004604c4010000117115045e64a0000dc1d
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74530567488513) c1416tlrl c1416tlrr
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 273336017213296) c1416tll c1416tlr
noncomputable def c1416trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x11e0dc45c65299291711719543db5d770c452992837117195e64a0dc45c6510f6d15dc311543db45770c4550f6dc45c311443db0d770c4550f6c35dc311443db5d770c45
noncomputable def c1416trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x43e25d75dc6550f8975d7719543e20d75dc6510f8915d7719543e24575dc6510f89c457719543e27115dc65004791711719443e20035dc6550f8800d7719443e20d75dc65
noncomputable def c1416trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 534681649175653) c1416trll c1416trlr
noncomputable def c1416trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x143e24577193210f8975dc64c843e20d77193250f8835dc64c843e24577193250f8800dc64c843e2711719322992800001c08000400000f0e10f8800dc64c943e271171932
noncomputable def c1416trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x10f45c45b830043d77116e0c050f45c45b730143d77116dcc010f0dc45b830047837136648010f0000090300051c45c3d18000471180f4e79928000365c8050f0dc45b73
noncomputable def c1416trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 356114486466866) c1416trrl c1416trrr
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 266373871699714) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74609774234693) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x1c4605d77115dc0d771c45c0037175d74575c35d77115c00d70dc4d771145c4437110000c0000), (unpackWindows 14 3 6 0x50f8843e200478479964a6400140143c010f79928a64a10f24f244000100000), c1416t⟩
theorem c1416tlll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlll.values = true := by
  decide +kernel
theorem c1416tllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllr.values = true := by
  decide +kernel
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 78722459175500) c1416tlll c1416tllr (by decide +kernel) c1416tlll_closed c1416tllr_closed
theorem c1416tlrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrl.values = true := by
  decide +kernel
theorem c1416tlrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrr.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74530567488513) c1416tlrl c1416tlrr (by decide +kernel) c1416tlrl_closed c1416tlrr_closed
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 273336017213296) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trll.values = true := by
  decide +kernel
theorem c1416trlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlr.values = true := by
  decide +kernel
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 534681649175653) c1416trll c1416trlr (by decide +kernel) c1416trll_closed c1416trlr_closed
theorem c1416trrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrl.values = true := by
  decide +kernel
theorem c1416trrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrr.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 356114486466866) c1416trrl c1416trrr (by decide +kernel) c1416trrl_closed c1416trrr_closed
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 266373871699714) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74609774234693) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 814609297
noncomputable def c1417tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc3c3300ccc30330000c3303000cc0c330
noncomputable def c1417tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0330c0c0f033300c00033000c0c0300c0c
noncomputable def c1417tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c1417tlll c1417tllr
noncomputable def c1417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf307ccc10f3070cc1cc3040cc13330700c13c00400c10c007030c30c33c30ccc00430c1
noncomputable def c1417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c1417tll c1417tlr
noncomputable def c1417trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3337c0cd03334f30d0c034f00d0cc34c0cd
noncomputable def c1417trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8003e300f8c032f33343ccdcf337c032
noncomputable def c1417trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1417trll c1417trlr
noncomputable def c1417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cf0cf30f3cf30f3c03cc30f3033ccc333cc0cc0333300ccc33ef0cf800330c0cc00f3
noncomputable def c1417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c1417trl c1417trr
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1417t⟩
theorem c1417tlll_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tlll.values = true := by
  decide +kernel
theorem c1417tllr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tllr.values = true := by
  decide +kernel
theorem c1417tll_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c1417tlll c1417tllr (by decide +kernel) c1417tlll_closed c1417tllr_closed
theorem c1417tlr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tlr.values = true := by
  decide +kernel
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c1417tll c1417tlr (by decide +kernel) c1417tll_closed c1417tlr_closed
theorem c1417trll_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417trll.values = true := by
  decide +kernel
theorem c1417trlr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417trlr.values = true := by
  decide +kernel
theorem c1417trl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1417trll c1417trlr (by decide +kernel) c1417trll_closed c1417trlr_closed
theorem c1417trr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417trr.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c1417trl c1417trr (by decide +kernel) c1417trl_closed c1417trr_closed
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 814609337
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x10d4400da4ce143510036933835151a4e070d0000471381c3435151c4e070d000004e07131035150029e70d11397000003000000000000c0091070000030010d2400da4c40000469381c34
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x43436938115150d0da4e04550d6400002834d2440000da1d0043436938094434900000401000000003100543514e07135050d44a79c4d4043514e07135045434000a7990000081c4c401
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74015874421584) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x50d4607135204d2440000070210d45e7135205435179c4d48110d4607135205435100028e7910d4436935205150d81c4e04545435e7138114010d81c4e045351380003697543510da4d481
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x435c4e045cd150d7138117345434029e45cc010d6938117345435a4e045ccd4544e070d4e004340000240cd45429e70d4e3513800005ca8d45400368d4e00011381c3539150d0000d96b
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179872526) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1157389148229) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x71381a4e000a79381c29e7000da81c4de7130da4c000a0000c0000), (unpackWindows 10 3 6 0x35151435110d44d44e45434010d10d24d244000100000), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74015874421584) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179872526) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1157389148229) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 814609357
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x5597955810f75e29e5501d41b00378a547506de29e29500000324895100000000000c0091070000030010f2400de544000047959a03c
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3c910000378740000922544010000159a0584400000000c4010164c37956660059329e5599810f2400001004000065e54401
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1165971629172) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf244000007023dd40a78a79b4010f29e5667510f75e54c424443dd29e54c6500011532488f4001679565e4d10f7437953194f7500de29e6d
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x43d5324762c010f000009030043de55975ec000432488f563dd4037956cc8f75029e55b3200011565e3d58001679599382
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179873038) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1164169274917) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x79599532432489565e78a7800de79564a7950de55e54c29e28378a0000c0000), (unpackWindows 8 3 6 0x10f7400163dd40010f10f24f244000100000), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1165971629172) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179873038) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1164169274917) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 814609377
noncomputable def c1420tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4795a223c10f2400de544183c9003795106214c00de54400000a11783000000000000c009107000003004c41c00000c01361b00000a0c
noncomputable def c1420tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x254d8795a22844d83c378c99d0010f5683267485361e5688a113625a117a64c95361e56888f13621a117a64c00496845e9931361b00378a54
noncomputable def c1420tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585869934862908) c1420tlll c1420tllr
noncomputable def c1420tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x214c40000de1d0000000031004000045e0c4013c9100003787583c9000004018535de568462254d7795a118810f2400001005885300000401
noncomputable def c1420tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6214d5a11797583dd00378c55000015a11797443dd795a0c454d83c3795a0958953003798311254de56860c536210de5684d
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1164169275429) c1420tlrl c1420tlrr
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 100820193672) c1420tll c1420tlr
noncomputable def c1420trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4a1178f0e8531000001c08000400000f0e8536000003c398953568458796254d5a11797588530000d8791254d5a1161e4f24400000702
noncomputable def c1420trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x254d80002a16e1254d5a225d8989535688976285360000a85ba54d8795a0f4685361e32694fa54d878c9a53e00012832694f9885356889762
noncomputable def c1420trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1451792146) c1420trll c1420trlr
noncomputable def c1420trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x10f000009038536117a6965a54d845e9a5969536037956e8a54d845e9a58695360378a85ba54d80000db7a8536117a69618000445e9a596
noncomputable def c1420trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4d83c3795768c0125a117939b4d896845e4e6d36250de3139b4d88400004cad36210037932b0043d5a1175ec01255683139b
noncomputable def c1420trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 340913029122307) c1420trrl c1420trrr
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585868131869038) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 80622282628701) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1e568a117800de0de555a1156830378c0000c0000), (unpackWindows 16 3 6 0x4d89401254d88654d88536189531254d88534d83c010f60f2443c985310f244000100000), c1420t⟩
theorem c1420tlll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlll.values = true := by
  decide +kernel
theorem c1420tllr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tllr.values = true := by
  decide +kernel
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585869934862908) c1420tlll c1420tllr (by decide +kernel) c1420tlll_closed c1420tllr_closed
theorem c1420tlrl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlrl.values = true := by
  decide +kernel
theorem c1420tlrr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlrr.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1164169275429) c1420tlrl c1420tlrr (by decide +kernel) c1420tlrl_closed c1420tlrr_closed
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 100820193672) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trll.values = true := by
  decide +kernel
theorem c1420trlr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trlr.values = true := by
  decide +kernel
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1451792146) c1420trll c1420trlr (by decide +kernel) c1420trll_closed c1420trlr_closed
theorem c1420trrl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trrl.values = true := by
  decide +kernel
theorem c1420trrr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trrr.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 340913029122307) c1420trrl c1420trrr (by decide +kernel) c1420trrl_closed c1420trrr_closed
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585868131869038) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 80622282628701) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 814609437
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf00cfc030f03c3c03cf03ccc00f30000c330303c0c0ff30
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1033040f3c0fcf0f0010f0f0033c0ffc0fff00c0f0333c
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd03f34fccd00f3433cd0c334f0cd3cc34ff0df03343ccd
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f300cf80f3e3ff37c032000f83033
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 814609457
noncomputable def c1422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c33ccc0f03c3ccf0f333303ccc00330000c330300ccc0303c
noncomputable def c1422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc13f304f0c1033043cc10030430c1cccf0f0013cc0730c1
noncomputable def c1422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1422tll c1422tlr
noncomputable def c1422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f2f33c83ccdcf337c03203334cccd3cc34c0cdf0337cccd
noncomputable def c1422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cf30330c3cf30f330cfbc33e300fbc03e00cf83033
noncomputable def c1422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1422trl c1422trr
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1422t⟩
theorem c1422tll_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tll.values = true := by
  decide +kernel
theorem c1422tlr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tlr.values = true := by
  decide +kernel
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1422tll c1422tlr (by decide +kernel) c1422tll_closed c1422tlr_closed
theorem c1422trl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422trl.values = true := by
  decide +kernel
theorem c1422trr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422trr.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1422trl c1422trr (by decide +kernel) c1422trl_closed c1422trr_closed
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 814609477
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x307c0cdfccf0333c3ccf0f001fc0f3f3303c0f3f030000c330303ccc0033c
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf830333f3cbf0f20f3cbfcf20c3cbc032fc0c8fccdfc3343ccdff334f0f2
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 814609497
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f3fc3cfc0f03c3ccf0f0303ccc0f0f330000c33030fccc0f03c
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c037f00d00307f0c1ff307f33c3c007333cf0cf0333c3ccf3f001
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf3033000fbc03ef0cf8fccdff3343ccdfcc37c0cdcf337c032
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cff0f30f3cf3cf30c3cf30f3fc0ccf333fccccf0f3
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 814609557
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x435828e7d70000029f7135001444360a7d70000039f713100000000000c0091070000030010d2400d84c40000461381b34
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x10a39f70d4d2440000d81d004343613809400007dc4c40100434e38e7d70434900000401000000003100400004e06d411
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1156032208732) c1425tll c1425tlr
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x144436135e0c010d28e7d77300434e39f5dcc010d0000090300010e7dc353800146138116e00435829f5dcc000400000d0e10d5ce38e39f4d2440000070210d5d828e39f4001460a7dc455115c00d8293443570d828e7d10d5ca38e39f4000429f70d4e
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18134588469) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x61380e39f28e7d829f39f70a7dc00360361338e38a38e60a38360a0000c0000), (unpackWindows 7 3 6 0x1401444010d10d24d244000100000), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1156032208732) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18134588469) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 814609597
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a48000e4740003f0cbc422d2000080400000032010000c632e90000618cba400000000601243800018022d201c9e4000249f8aac
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfc5624c04580004830000c65d20c00061974830012fc319756920000382002327e1954004b18c65d00138631974002000058e
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18671270949) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93f001c8727bf0cc318c6300018000), (unpackWindows 5 3 5 0x8b22d2b4900020000), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18671270949) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 814617237
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013033c0100c303030c0301
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0f200fb03ec3370323307cc103340f2
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 814617257
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0700100c0c303033c01
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303cb0f200f8032c3040cdc337032
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 814617277
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c303030301
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fb032c3040cdc3340f2
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 814617297
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c04c0100c0c303033c01
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3c803ec0cf032c3040cdc3340f2
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 814617337
noncomputable def c1431tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc33c303f0c033303c0c00c30000c03030cc0c03c30
noncomputable def c1431tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033300c03033cc0c00033c00ccc3c03cf0cf3c0300c
noncomputable def c1431tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1431tlll c1431tllr
noncomputable def c1431tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0043ccccf3300001ccc3030cc00c33c30c0cc3330cc
noncomputable def c1431tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd00304f0c13f3040f013f00403013cc04ff01
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1431tlrl c1431tlrr
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c1431tll c1431tlr
noncomputable def c1431trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030df0c34f30d0f0373c0d0c037300d3c034fc0d
noncomputable def c1431trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c80032f00c80c32f333403cd0c33730cd03337c3cd
noncomputable def c1431trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1431trll c1431trlr
noncomputable def c1431trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fbc3f2000fbc03e033cbccf2f0cc800f2f03c803f2
noncomputable def c1431trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf30cccf3333cc3cc3c33f0cf83033cc0cf3c33
noncomputable def c1431trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c1431trrl c1431trrr
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 5 3 2 0xfcc3f00), c1431t⟩
theorem c1431tlll_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlll.values = true := by
  decide +kernel
theorem c1431tllr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tllr.values = true := by
  decide +kernel
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1431tlll c1431tllr (by decide +kernel) c1431tlll_closed c1431tllr_closed
theorem c1431tlrl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlrl.values = true := by
  decide +kernel
theorem c1431tlrr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlrr.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1431tlrl c1431tlrr (by decide +kernel) c1431tlrl_closed c1431tlrr_closed
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trll_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trll.values = true := by
  decide +kernel
theorem c1431trlr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trlr.values = true := by
  decide +kernel
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1431trll c1431trlr (by decide +kernel) c1431trll_closed c1431trlr_closed
theorem c1431trrl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trrl.values = true := by
  decide +kernel
theorem c1431trrr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trrr.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c1431trrl c1431trrr (by decide +kernel) c1431trrl_closed c1431trrr_closed
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 814617377
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c303030301
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f80f203370cdc0cb0f2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 814617457
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fb032c3040cdc3340f2
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 814617477
noncomputable def c1434tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x130ad9d69b8aaea01da6e130a80769b8aaeb675a6e2aba800058c000000006012438000180aace000060130a800058c
noncomputable def c1434tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23520000806abada765cc4c2b69d9732abad9d65cc4c2b69da6e2aba80765cc4c2a01d973130ad9d65cc
noncomputable def c1434tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c1434tlll c1434tllr
noncomputable def c1434tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada7672d4c2a01d9cb6abad9d672d4c2b6759cb61558003b1d235201da045a920003b1d5d56000ec76aba807672d
noncomputable def c1434tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a60eb3ad55755baceb558556eb3ad561558eceb552353675a1048d4da768415d563b3ad55a980eceb55
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308583487277) c1434tlrl c1434tlrr
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1434tll c1434tlr
noncomputable def c1434trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755ced3b555d56eb4ed56155bad3b556a60eb4ed561558ed3b5585573b3ad55a984eceb555d563b4ed55a980ed3b55
noncomputable def c1434trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a60000eb697558003ada8556000eb6a15580003826a613b4ed55a9200003825d560000e08002000068e
noncomputable def c1434trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776619861) c1434trll c1434trlr
noncomputable def c1434trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada6a613b3ab6a155baceada85563b3ab69a980eceada5d56eb3ab69a983aceada
noncomputable def c1434trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a000120e155ced3ada6a613b4eb69a983ad3ada6a603b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c1434trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c1434trrl c1434trrr
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 10 3 5 0x130ad5756a600236155aeab2352d4900020000), c1434t⟩
theorem c1434tlll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlll.values = true := by
  decide +kernel
theorem c1434tllr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tllr.values = true := by
  decide +kernel
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c1434tlll c1434tllr (by decide +kernel) c1434tlll_closed c1434tllr_closed
theorem c1434tlrl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlrl.values = true := by
  decide +kernel
theorem c1434tlrr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlrr.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308583487277) c1434tlrl c1434tlrr (by decide +kernel) c1434tlrl_closed c1434tlrr_closed
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trll.values = true := by
  decide +kernel
theorem c1434trlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trlr.values = true := by
  decide +kernel
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776619861) c1434trll c1434trlr (by decide +kernel) c1434trll_closed c1434trlr_closed
theorem c1434trrl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trrl.values = true := by
  decide +kernel
theorem c1434trrr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trrr.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709510874) c1434trrl c1434trrr (by decide +kernel) c1434trrl_closed c1434trrr_closed
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514723034) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581832021) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 814617497
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c3030f0301
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03e30cc0f203370cdc0cb0f2
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 814625217
noncomputable def c1436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff0f007cf000c0c3033c0ff0
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccdf0340cdc3343cd
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1436tll c1436tlr
noncomputable def c1436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbf320ccb3323cc803e
noncomputable def c1436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc333cfbf3e30cccf3
noncomputable def c1436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1436trl c1436trr
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tll.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlr.values = true := by
  decide +kernel
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436trl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trl.values = true := by
  decide +kernel
theorem c1436trr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trr.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1436trl c1436trr (by decide +kernel) c1436trl_closed c1436trr_closed
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 814633217
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cc1f3040c100c0c30f0070c1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333cccc33c0c803ec0f8333
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 25134673217
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c33fff7cfd3ff7032c3f70c103f7c0100c0c300304cfd
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 814689237
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf830330fff400c1f03f7c03203f3000cc00f30f3f0000c3303000030f001
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 814689437
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0fff0f3fcfc3f033fcfcff3f3f0fc0f3f030000c330303cfc0f0fc
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf830333fff7fffdf00c8f0fdfc3f400c1ffff0f001f03f43ffd
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 814689457
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf830330cff43ffdf00c8f00100304f3f0000c3303003ff3c0fd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 814689597
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303303fcfc0320cff43ffd000f8f00100304f3f0000c3303003ff3c0fd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 2094697217
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1f0040c100c303030c30c1
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803eff040fdc3f703e
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 3374697217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c30c0040c1
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cf03203f70fd00c803e
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 4654697217
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e03f70fdc0c80fe
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 5934697217
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030040c1
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3fb03330cc03e03f70fdc0c80fe
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 9774697217
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff07cc10f073c103070c100c0c30f004cc1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803ec0f40fdc3f703e
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 11054697217
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c30f0070c1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03ec3f703200f80fe
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 12334697217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc103f43c1cf04fc1f0040c100c0c3030070c1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cc33f0cc00fc3f8033c0c803e03fb033
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 16174697217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 17454697217
noncomputable def c1451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c30f0c00c1
noncomputable def c1451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1451tll c1451tlr
noncomputable def c1451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ff80fef0c803ef0fb0fe
noncomputable def c1451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f30cfc3330fccff
noncomputable def c1451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1451trl c1451trr
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451tll_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tll.values = true := by
  decide +kernel
theorem c1451tlr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tlr.values = true := by
  decide +kernel
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1451tll c1451tlr (by decide +kernel) c1451tll_closed c1451tlr_closed
theorem c1451trl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451trl.values = true := by
  decide +kernel
theorem c1451trr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451trr.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1451trl c1451trr (by decide +kernel) c1451trl_closed c1451trr_closed
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 18734697217
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c30f0070c1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0fec3f703200fb0fe
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 22574697217
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 23854697217
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 25134697217
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1455tll c1455tlr
noncomputable def c1455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc330fcc3fe00f80fec3fb3fe
noncomputable def c1455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ffffccc3f03fccff
noncomputable def c1455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1455trl c1455trr
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455trl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455trl.values = true := by
  decide +kernel
theorem c1455trr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455trr.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1455trl c1455trr (by decide +kernel) c1455trl_closed c1455trr_closed
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 814705237
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010304ccc00c0c30c033ccc
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfff200fb3f2c3f70320fc8ff2
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 814705257
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f7c0103070c13333ccc00c0c30f033001
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccff2ffc803ef3c83f200cb03233cb3f2
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 814705277
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303333c01
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f8ff2c0c83f2cfcbff2
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 814705337
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x42d334d61a5c0042cd61a813042c900361a5c10b4c33586970010b0d86a0240000000000c0091070000030000001a81e5440000461a81e2c
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x10b2400001004b4d70cd358742d35cd34d61d0b2570000d8744ce4400cd358133910cd34d604ce44d34d3580b4d700335874
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338172840037728) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x400000b0e10b4c361a3a0442d335868e812c91000001c08b4ce0cd35d450000207951004b2440000dd1d2d33800cd7514b4ce34d35d45
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x42d86a04decb4ce34d6116a0042c0000240cb4ce0036116a10b4c335d5ce842d334d7573a00011a81e2d58b4ce0cd6116a
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73431059486482) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x61a81a81e35868361a34d60335800360d34d0cd3400cd0000c0000), (unpackWindows 7 3 6 0x42d32d338010b10b24b244000100000), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338172840037728) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73431059486482) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 814705477
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f7cfc00c0c3033f3c01
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cfff20fcb3f23fc803e
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 4654713217
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303200fb0fd33f7cfd03070c100c0c30f0040fd
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cc0f0f3f3cfcfccff3c3f8c330fcfff3
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 5934713217
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec3f4cfdf3f40c1c304c0100c0c30f0040fd
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f330cc3f33fcc0cf
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 11054713217
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c0103070c1f3c0ff000c0c3033c3ff0
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33e3ccbf3200f8f3e
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 17454713217
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40c1c307c3000c0c30f0040fd
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fc3ffcfff3f33fccc3333fbcfe0fcfff3
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 18734713217
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3333f7cfdc0cb0c103f7c0100c0c3003070fd
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 22574713217
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1466tll c1466tlr
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccffffccc3f0fff3f330cc3f30ff803e03fb0fecff8ff3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 23854713217
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccf3ff000f83ffe0c0cfc0fdfc3f4f001000c3303000307c032
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 815369237
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8fcd0f373cdff340c1c333c01003003033c3cf003330c1
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
