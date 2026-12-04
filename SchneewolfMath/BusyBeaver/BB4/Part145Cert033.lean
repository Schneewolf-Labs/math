import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2722M : Machine 4 := unpackMachine4 9090292477
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000f80ca04002d1947a8000b0bd1ea14740000281000a0001430002d1f050c00000000600e828000180000147c0600aa38070ba0
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa9d19463f2aa70bd18fc055328f9c201557a3e708aa380004030154ca329340555e8ca4d0000ca3e0540005e8f8150154385e8740550000382
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1405528061973) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x385e17a5194a3e001c2f47b28fbd18ca300018000), (unpackWindows 5 3 5 0xaa51d0551c0028000), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1405528061973) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 11650292477
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c3e01cbac0002cb7250c2a8e01cb680002cb767a800012dc8600002800050c00000000600e828000180000167c8600002d9f250c
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1bb3e4540003e432810001b90ca054740003915000b6ecb70147400002812c3f6ecbac0b0fcb76eb0000b2ecb7000000003281
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760154369712) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154396eb280586edd97d01540000e080556ecfaca0161bb33f840580e5d97d0154396ec740580e4cfe10161d933f84058765d97d
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aab6ec99bc0556eccc572aaa01c99bcaaacbb266f2aab2dd98fc0550e4cc572a8e000100c002c99882b000b66620ac055764cc57
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22941121226) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124107029) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6eddecba3977b2d8e5b96ed6eca5d94b72b3e401cb767eeccec9839300018000), (unpackWindows 6 3 5 0x5800aa51d0551c0028000), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760154369712) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22941121226) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124107029) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 14210292477
noncomputable def c2724tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c330303c0c30330
noncomputable def c2724tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c30f00c00c30fcf03ccc3f3303c3c0300c
noncomputable def c2724tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c2724tlll c2724tllr
noncomputable def c2724tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c300f0cc3c30f30cf0c30330cccc33f30c
noncomputable def c2724tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4ccf1f33c40cf1300c400f1c03c70cf1
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c2724tlrl c2724tlrr
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2724tll c2724tlr
noncomputable def c2724trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333730cd03337c0cd3f3c7fcf13033430cd
noncomputable def c2724trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c833cdccf34fccdf33343ccdcf337fccd
noncomputable def c2724trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2724trll c2724trlr
noncomputable def c2724trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cb0cf2333cbc0f2003cb00f2303c80cf2
noncomputable def c2724trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff333f0c3ff303fc0fcb30030c0fc333f
noncomputable def c2724trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2724trrl c2724trrr
noncomputable def c2724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2724trl c2724trr
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2724t⟩
theorem c2724tlll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlll.values = true := by
  decide +kernel
theorem c2724tllr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tllr.values = true := by
  decide +kernel
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c2724tlll c2724tllr (by decide +kernel) c2724tlll_closed c2724tllr_closed
theorem c2724tlrl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlrl.values = true := by
  decide +kernel
theorem c2724tlrr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlrr.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c2724tlrl c2724tlrr (by decide +kernel) c2724tlrl_closed c2724tlrr_closed
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724trll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trll.values = true := by
  decide +kernel
theorem c2724trlr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trlr.values = true := by
  decide +kernel
theorem c2724trl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2724trll c2724trlr (by decide +kernel) c2724trll_closed c2724trlr_closed
theorem c2724trrl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trrl.values = true := by
  decide +kernel
theorem c2724trrr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trrr.values = true := by
  decide +kernel
theorem c2724trr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2724trrl c2724trrr (by decide +kernel) c2724trrl_closed c2724trrr_closed
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2724trl c2724trr (by decide +kernel) c2724trl_closed c2724trr_closed
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 15490292477
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030cfc030030cfccc333303ccc0300cf0cc3033030cc3f030000c3303000cc03330
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c700f13c3c70cf13c0c7f30c300c7330cf0c30330c3cc3000f1
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccdcf334fccdf33370ccd333343ccdfc337c0cd3c337fcf1cf3c4fcf1303340ccd
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0c0ffccf2cc00f303fc33cbc0f2033cb00f2f00c800f2303c8ccf2
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 16770292477
noncomputable def c2726tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30c30cf0c30030cfccc0300cc0c333330f0cc03330c0cc00030cc0c0033030cc0f330
noncomputable def c2726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4c0313cc33f30cf00c70cf1
noncomputable def c2726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2726tll c2726tlr
noncomputable def c2726trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f2c03c8c0f2fc0c8c0323c0c800f23f3343ccdcf334cccd033370ccdf3337fccd
noncomputable def c2726trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccff333fcc0fff0030c0fff03fff3cbccf23f3cb0cf2fc3c80cf2333cb3003
noncomputable def c2726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2726trl c2726trr
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2726t⟩
theorem c2726tll_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tll.values = true := by
  decide +kernel
theorem c2726tlr_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tlr.values = true := by
  decide +kernel
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2726tll c2726tlr (by decide +kernel) c2726tll_closed c2726tlr_closed
theorem c2726trl_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726trl.values = true := by
  decide +kernel
theorem c2726trr_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726trr.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2726trl c2726trr (by decide +kernel) c2726trl_closed c2726trr_closed
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 18050292477
noncomputable def c2727tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x15c4522830000500000a0c3d85400002830f605000003000000000000c007205000003003c81400000c00000071148300
noncomputable def c2727tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61528c7e06970f61549f70a4400528c7e06970000549f7112854a1c00d27c80a5cf00349f206973c00d27c80f61549f71128
noncomputable def c2727tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90739777511200) c2727tllll c2727tlllr
noncomputable def c2727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2973df70c7d80a5cf45231f606973d148c7d80a5cf0d231f602973c000c7d81a5cf00031f606973c348c7d80a69a49f81a5c14a6927e06971529a49f81a5c0052927e06971529a31f81a5c29a68c7e06971a69a31f81a5c6152927e06971a69a49f81a5c
noncomputable def c2727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90822216784476) c2727tlll c2727tllr
noncomputable def c2727tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cf2000001404f61571148a7c2872000001405a5cf71149f602973c00d27d81a5cf00349f602973dc4527d80f61500348a7c
noncomputable def c2727tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x528349f707573d80000d21500001f7114854a1c80000d215000000003140400004520c5015cf600000303573c80000d215
noncomputable def c2727tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408846526842113) c2727tlrll c2727tlrlr
noncomputable def c2727tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x69a5c349f80f552970d27e03d29a5c349f80f5a69770c7e03d54a5dc31f80f4a69770c7e03d14a5c349f80f5a69748c7e03d54a5d231f80f4a69748c7e03d69a5c031f80f4529700c7e03d54a5c031f80f4a69700c7e03d14a5d231f80f4529770c7e03d
noncomputable def c2727tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428028071500829) c2727tlrl c2727tlrr
noncomputable def c2727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463785563463520) c2727tll c2727tlr
noncomputable def c2727trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cf60349f55c573d87dc455495cf61f711495573d849f70c4554a5d149f80f4a6974527e03d69a5d149f80f573d80000d549
noncomputable def c2727trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61528349f5dc8014a7dc4574a61529f7115d29854a000007025cf6000d231f573d871148c7d0052800001c09854a0000d74a
noncomputable def c2727trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408847687079281) c2727trlll c2727trllr
noncomputable def c2727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x69a68349f5e09529a0d27d78229a68349f5e09a69a70c7d78254a69c31f5e08a69a70c7d78214a68349f5e09a69a48c7d78254a69231f5e08a69a48c7d78269a68031f5e08529a00c7d78254a68031f5e08a69a00c7d78214a69231f5e08529a70c7d782
noncomputable def c2727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428029011023730) c2727trll c2727trlr
noncomputable def c2727trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2973df711612ca5cf0000d84b6973c0003612c529749f70f476973dc45260cda5cf49f7183354a5d27dc3d1da5cf000018332973c0000200d529700000f0f14a1c0000200d529a4527d78229a69149f5e09a69a4527d78254a1c0000200da5cf00349833
noncomputable def c2727trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x69a5dc4523dfd529771148f7f29a5dc4523dfca69700348f7f69a5df70c3dfd529700348f7f69a5c00d23dfda69745230f7f69a5c348c3dfca69745230f7f69a5c000c3dfca5cf0d27d8732973d149f61cca69700030f7f29a5c348c3dfca6977dc30f7f
noncomputable def c2727trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463785563543627) c2727trrl c2727trrr
noncomputable def c2727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90822538680194) c2727trl c2727trr
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90809653780541) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1149f0d27dc31f48c7c031f49f71c45200349f7117dc31148c0d230000c0000c0000), (unpackWindows 20 3 6 0x69a68a69a54a68529a5cf61a69729a5d529714a5cf6156973ca5cf61528014a5cf20a1c854a1c5287000140000), c2727t⟩
theorem c2727tllll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tllll.values = true := by
  decide +kernel
theorem c2727tlllr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlllr.values = true := by
  decide +kernel
theorem c2727tlll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90739777511200) c2727tllll c2727tlllr (by decide +kernel) c2727tllll_closed c2727tlllr_closed
theorem c2727tllr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tllr.values = true := by
  decide +kernel
theorem c2727tll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90822216784476) c2727tlll c2727tllr (by decide +kernel) c2727tlll_closed c2727tllr_closed
theorem c2727tlrll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrll.values = true := by
  decide +kernel
theorem c2727tlrlr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrlr.values = true := by
  decide +kernel
theorem c2727tlrl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408846526842113) c2727tlrll c2727tlrlr (by decide +kernel) c2727tlrll_closed c2727tlrlr_closed
theorem c2727tlrr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrr.values = true := by
  decide +kernel
theorem c2727tlr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428028071500829) c2727tlrl c2727tlrr (by decide +kernel) c2727tlrl_closed c2727tlrr_closed
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463785563463520) c2727tll c2727tlr (by decide +kernel) c2727tll_closed c2727tlr_closed
theorem c2727trlll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trlll.values = true := by
  decide +kernel
theorem c2727trllr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trllr.values = true := by
  decide +kernel
theorem c2727trll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408847687079281) c2727trlll c2727trllr (by decide +kernel) c2727trlll_closed c2727trllr_closed
theorem c2727trlr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trlr.values = true := by
  decide +kernel
theorem c2727trl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428029011023730) c2727trll c2727trlr (by decide +kernel) c2727trll_closed c2727trlr_closed
theorem c2727trrl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trrl.values = true := by
  decide +kernel
theorem c2727trrr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trrr.values = true := by
  decide +kernel
theorem c2727trr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463785563543627) c2727trrl c2727trrr (by decide +kernel) c2727trrl_closed c2727trrr_closed
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90822538680194) c2727trl c2727trr (by decide +kernel) c2727trl_closed c2727trr_closed
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90809653780541) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 21890292477
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030330c300c43330000c3303000cc33330
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f333cb3003cc0fcc032303340ccd33334c0f2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 24450292477
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf130334330c300c400f10ccc33330000c3303000cc0300c
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ff333ff33c3cc0ff333f333cb300333334c032303c833c3
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 130308477
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb00d03370cdc0c40f100c0c3030330f1
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cf32f0c8332cccbf32
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 130316477
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc03c3370320c0c0f1c3c4c0c00c0c30c0c40cd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 181548477
noncomputable def c2732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c2732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fccc0c40f10f333ccc330cccf330fcc
noncomputable def c2732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2732tll c2732tlr
noncomputable def c2732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303200fb3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c2732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c2732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2732trl c2732trr
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2732t⟩
theorem c2732tll_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tll.values = true := by
  decide +kernel
theorem c2732tlr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tlr.values = true := by
  decide +kernel
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2732tll c2732tlr (by decide +kernel) c2732tll_closed c2732tlr_closed
theorem c2732trl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732trl.values = true := by
  decide +kernel
theorem c2732trr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732trr.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2732trl c2732trr (by decide +kernel) c2732trl_closed c2732trr_closed
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 24450356477
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff3c3300c3c33f0f0fdc3c40fdc0c403030c0c0c03c7032
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 133572477
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4fccf3303cccf33fcc
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2734tll c2734tlr
noncomputable def c2734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdcfc4ff1ffc70fd
noncomputable def c2734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2734trl c2734trr
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734trl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trl.values = true := by
  decide +kernel
theorem c2734trr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trr.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2734trl c2734trr (by decide +kernel) c2734trl_closed c2734trr_closed
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 136772477
noncomputable def c2735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c2735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fccf3303cccf33fcc
noncomputable def c2735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2735tll c2735tlr
noncomputable def c2735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc403d
noncomputable def c2735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cefff7032c03b0ce
noncomputable def c2735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2735trl c2735trr
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2735t⟩
theorem c2735tll_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tll.values = true := by
  decide +kernel
theorem c2735tlr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tlr.values = true := by
  decide +kernel
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2735tll c2735tlr (by decide +kernel) c2735tll_closed c2735tlr_closed
theorem c2735trl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735trl.values = true := by
  decide +kernel
theorem c2735trr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735trr.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2735trl c2735trr (by decide +kernel) c2735trl_closed c2735trr_closed
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 139972477
noncomputable def c2736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c2736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc0f333cc3f33031
noncomputable def c2736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2736tll c2736tlr
noncomputable def c2736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c2736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2736trl c2736trr
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2736t⟩
theorem c2736tll_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tll.values = true := by
  decide +kernel
theorem c2736tlr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tlr.values = true := by
  decide +kernel
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2736tll c2736tlr (by decide +kernel) c2736tll_closed c2736tlr_closed
theorem c2736trl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736trl.values = true := by
  decide +kernel
theorem c2736trr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736trr.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2736trl c2736trr (by decide +kernel) c2736trl_closed c2736trr_closed
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 149572477
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03033cc0ffc333f003fc33ff000fc03f30cfcc03330000c33030cccc033f0
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f3b300333338c03230338c3ce03ff40cfd333f40ff1300c400f1303f4cffd
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 152772477
noncomputable def c2738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c2738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc7331ff330310f333cc3f30c31
noncomputable def c2738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2738tll c2738tlr
noncomputable def c2738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3cec0cb00ecff4ffdfff40ce
noncomputable def c2738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2738trl c2738trr
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2738t⟩
theorem c2738tll_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tll.values = true := by
  decide +kernel
theorem c2738tlr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tlr.values = true := by
  decide +kernel
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2738tll c2738tlr (by decide +kernel) c2738tll_closed c2738tlr_closed
theorem c2738trl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trl.values = true := by
  decide +kernel
theorem c2738trr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trr.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2738trl c2738trr (by decide +kernel) c2738trl_closed c2738trr_closed
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 155972477
noncomputable def c2739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c2739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0f43f1cfc4ff1c0c40f1cf30fccff330f1
noncomputable def c2739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2739tll c2739tlr
noncomputable def c2739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c83323ff7ffdc3f43fdcff7032
noncomputable def c2739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc03330fcc30f3b3cec0380cec338c03
noncomputable def c2739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2739trl c2739trr
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2739t⟩
theorem c2739tll_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tll.values = true := by
  decide +kernel
theorem c2739tlr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tlr.values = true := by
  decide +kernel
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2739tll c2739tlr (by decide +kernel) c2739tll_closed c2739tlr_closed
theorem c2739trl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739trl.values = true := by
  decide +kernel
theorem c2739trr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739trr.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2739trl c2739trr (by decide +kernel) c2739trl_closed c2739trr_closed
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 159172477
noncomputable def c2740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0c33333f000c0c300fc0ff0
noncomputable def c2740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7031cf30fccff300f1
noncomputable def c2740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2740tll c2740tlr
noncomputable def c2740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefff7032c03b3fd03f70fd0ff4ffd
noncomputable def c2740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc030f3b3ce300c303
noncomputable def c2740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2740trl c2740trr
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2740t⟩
theorem c2740tll_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tll.values = true := by
  decide +kernel
theorem c2740tlr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tlr.values = true := by
  decide +kernel
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2740tll c2740tlr (by decide +kernel) c2740tll_closed c2740tlr_closed
theorem c2740trl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trl.values = true := by
  decide +kernel
theorem c2740trr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trr.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2740trl c2740trr (by decide +kernel) c2740trl_closed c2740trr_closed
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 165572477
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fec0cb03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 168772477
noncomputable def c2742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c2742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4fccf3303cccf33fcc
noncomputable def c2742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2742tll c2742tlr
noncomputable def c2742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f40fdcfc4ff1ffc70fd
noncomputable def c2742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecffb03efff703200f80fe
noncomputable def c2742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2742trl c2742trr
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2742t⟩
theorem c2742tll_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tll.values = true := by
  decide +kernel
theorem c2742tlr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tlr.values = true := by
  decide +kernel
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2742tll c2742tlr (by decide +kernel) c2742tll_closed c2742tlr_closed
theorem c2742trl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trl.values = true := by
  decide +kernel
theorem c2742trr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trr.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2742trl c2742trr (by decide +kernel) c2742trl_closed c2742trr_closed
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 171972477
noncomputable def c2743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c2743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f13f33fccc0c43f1
noncomputable def c2743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2743tll c2743tlr
noncomputable def c2743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc32c0f8c3efff70320ff73fd3ff4c32
noncomputable def c2743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033ffbffe300c3fec3f8cfef3fb3fe
noncomputable def c2743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2743trl c2743trr
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2743t⟩
theorem c2743tll_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tll.values = true := by
  decide +kernel
theorem c2743tlr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tlr.values = true := by
  decide +kernel
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2743tll c2743tlr (by decide +kernel) c2743tll_closed c2743tlr_closed
theorem c2743trl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743trl.values = true := by
  decide +kernel
theorem c2743trr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743trr.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2743trl c2743trr (by decide +kernel) c2743trl_closed c2743trr_closed
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 181572477
noncomputable def c2744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c2744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fccc0c73cc3333ccc0f30fcc
noncomputable def c2744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2744tll c2744tlr
noncomputable def c2744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2744trl c2744trr
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2744t⟩
theorem c2744tll_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tll.values = true := by
  decide +kernel
theorem c2744tlr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tlr.values = true := by
  decide +kernel
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2744tll c2744tlr (by decide +kernel) c2744tll_closed c2744tlr_closed
theorem c2744trl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trl.values = true := by
  decide +kernel
theorem c2744trr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trr.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2744trl c2744trr (by decide +kernel) c2744trl_closed c2744trr_closed
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 184772477
noncomputable def c2745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c2745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7fcc0f333cc3f33031
noncomputable def c2745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2745tll c2745tlr
noncomputable def c2745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2745trl c2745trr
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2745t⟩
theorem c2745tll_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tll.values = true := by
  decide +kernel
theorem c2745tlr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tlr.values = true := by
  decide +kernel
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2745tll c2745tlr (by decide +kernel) c2745tll_closed c2745tlr_closed
theorem c2745trl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745trl.values = true := by
  decide +kernel
theorem c2745trr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745trr.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2745trl c2745trr (by decide +kernel) c2745trl_closed c2745trr_closed
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 191172477
noncomputable def c2746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c2746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1ff330310f333cc3f300f1
noncomputable def c2746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2746tll c2746tlr
noncomputable def c2746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffdc0cb03e0ff73fdc0f40fdc3f4ffd
noncomputable def c2746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc30ffb3fe300fcc3
noncomputable def c2746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2746trl c2746trr
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2746t⟩
theorem c2746tll_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tll.values = true := by
  decide +kernel
theorem c2746tlr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tlr.values = true := by
  decide +kernel
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2746tll c2746tlr (by decide +kernel) c2746tll_closed c2746tlr_closed
theorem c2746trl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trl.values = true := by
  decide +kernel
theorem c2746trr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trr.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2746trl c2746trr (by decide +kernel) c2746trl_closed c2746trr_closed
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 133580477
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0380fdcfc4ff1ffc70fd
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 136780477
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0380fdcfc4ff1ffc70fd
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 139980477
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c03b0fd3fc7ff103f4032
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 143180477
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0cb00e000c0fdcfc4ff1ffc70fd
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 149580477
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2818c7d0000ac631f40002d9f3a4c000afb3e930002b1f3a4c51f60031f40002818fa4c000ac63e930002800050c00000000600e82800018051f6000e930002d98fa4c
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e7328151d0000e65400031f328151d00000a040000003281000167cca04058d9f67d00162c7ce990058b1f67d0000afb31f40002b1f67d0000b67d9f40058d9f3a64
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764987344) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a018c63e0168c6318f8fba000060e2a8e063e7b40550000382016800318f8aa38073da1000af9e62a400059f39950001663e6540003ecf9950154c7cf274002becf9c5
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c68fb3ed38aa380004030169663ed38b1a598fb4e0168fb3ed38b1a018fb4e0168c63ed3805a59f663e0168fb318f805a31f663e0168063ed38b1a318fb4e
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24253089342) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51968405) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x167d98fb59f363e6fb3ecc7b18f031efb32cc6318c031800300018000), (unpackWindows 7 3 5 0xa3ec05880aa51d0551c0028000), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764987344) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24253089342) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51968405) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 152780477
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330c0c3333cf000c0c30f0c3ff0
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c31ff3303130c4f31
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2752tll c2752tlr
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f0cecf3b0323ff7ffdc0383fd33f7cfd03f73f13fc7ff1c3f73fd
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 155980477
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303033031
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0cb00e300f032ffc40fdc3f4c32
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 159180477
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300f0fd3fc7ff103f7032
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 165580477
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0f80fdcfc4ff1ffc70fd
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 168780477
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c703130c70f13f30cccf333c3000c0c303033fcc
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c0fbffdc0cb0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 171980477
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330cb03e300f0fd3fc7ff103f7032
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 175180477
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0f80fdcfc4ff1ffc70fd
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 181580477
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1ff33ccc3f330313030ff0ffc0cf000c0c30f3c0ccc
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c0fbffdc0cb0fecff70fd0ff7ff1cfc4ff103f4ffd
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 184780477
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1f030ccc00c0c303033ccc
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f7032c0fbff10fc73f13fc40fd
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 191180477
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f1f030ccc00c0c303033ccc
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f032c0f8c03c0f40fdcfc4ff1ffc70fd
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 1410388477
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c0c00c0c30c033031
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cff2c0c83f2cfcbff2
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 2690388477
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d03f70fdc0c40f100c0c3030330f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc0f333cff2f3c83f2cfcbff2
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 5250388477
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333fff20fcb3f23fc8003
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 7810388477
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40fd3c3303103c4c0c0c3000c00c0c30c03330c
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2300cc0fc3c83f200cb03203cb3f2
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 11650388477
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b372ccb34008de732cd0023601cb340acd8072cd002372ccb34008de659cc802372ce7320002800050c00000000600e8280001800236396732008de739cc8
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1583965fb400466597ed015839537440566654dd100103965fb40046654dc100112ccb745474000379551d00000a040000003281001039537040046732dd1
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742466464976) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1995205c0550e54a1f2a8e000100c0004a904030001995100c0004b2fba200019cbee88055000038200112ce5fb400467397ed2a8e01bee88002cb2fbb2
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cb32a5f00019cca97c00be73993f2a8e01ca97c0004b32a5f002f99664fc05be65993f51ee000e4fc00b8e5993f016e39664fc00bcb3993f
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749291051) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23192770541) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce659ce6591cb3995072a6732966401c80018000), (unpackWindows 7 3 5 0x2b005528e80010551c0028000), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742466464976) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749291051) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23192770541) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 14210388477
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7c0c00c0c303033031
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fcff2c0c83f2cfcbff2
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 18050388477
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f703100c0c3030300f1
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc03cfc8ff2ffcbc03
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 24450388477
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f2c3f43fdcff40f1c3c4c0c00c0c30c0c40fd
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffcf0cfc33fc8c030f0ccff
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 130396477
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc03c3f70320f0c0f1c3c4c0c00c0c30c0c40fd
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 1730292477
noncomputable def c2771tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5e800854c557a0461ea2d5e81187a8557a0021530002e1f050c0000000060000061f0180000a000143000281187a8
noncomputable def c2771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c3e05400000032810000f80ca0555600089e02aad87c2d5156b61f0b54b5ad87c2d52d5600089e0
noncomputable def c2771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22919711572) c2771tll c2771tlr
noncomputable def c2771trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bd50000da255aa8c3e1d6d6aa30f87501540000e0abd50008c6d2aaa044fac556a8113eb1b5aa044fac4aaaa30f875
noncomputable def c2771trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5aa04618fcaaa811863f55aa04618fcaa380004032aac8c3eb0956b230fac2b5ac8c3eb0baad8000403
noncomputable def c2771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22853778114) c2771trl c2771trr
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817049629) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x118c3e08c3c0040000), (unpackWindows 12 3 5 0xb57aaaf6d6b2ad62aad6b5556a9555af5402a80028000), c2771t⟩
theorem c2771tll_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tll.values = true := by
  decide +kernel
theorem c2771tlr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tlr.values = true := by
  decide +kernel
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22919711572) c2771tll c2771tlr (by decide +kernel) c2771tll_closed c2771tlr_closed
theorem c2771trl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trl.values = true := by
  decide +kernel
theorem c2771trr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trr.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22853778114) c2771trl c2771trr (by decide +kernel) c2771trl_closed c2771trr_closed
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817049629) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 3010292477
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303c7330ccc030330c300c43330cccc33030000c0303000cc0300c
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03f330f303c8ccf2cc00c0ccd3333400cd333c4c00d30334c032
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 4290292477
noncomputable def c2773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f0cf03030ccc33f0c
noncomputable def c2773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2773tll c2773tlr
noncomputable def c2773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd333730d003700d0c340cd
noncomputable def c2773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303cc03ccc80f2c3c8f03
noncomputable def c2773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2773trl c2773trr
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2773t⟩
theorem c2773tll_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tll.values = true := by
  decide +kernel
theorem c2773tlr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tlr.values = true := by
  decide +kernel
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2773tll c2773tlr (by decide +kernel) c2773tll_closed c2773tlr_closed
theorem c2773trl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773trl.values = true := by
  decide +kernel
theorem c2773trr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773trr.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2773trl c2773trr (by decide +kernel) c2773trl_closed c2773trr_closed
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 5570292477
noncomputable def c2774tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c2774tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3330c3c33c0c3fc3ff0303030c
noncomputable def c2774tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c2774tlll c2774tllr
noncomputable def c2774tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4331c0c4c31f0c7331
noncomputable def c2774tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d033700d33c7cf1003430d
noncomputable def c2774tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2774tlrl c2774tlrr
noncomputable def c2774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2774tll c2774tlr
noncomputable def c2774trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb032ccc8fcdf3343cdcf37fcd
noncomputable def c2774trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0030fcb3f2000cc03
noncomputable def c2774trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2774trll c2774trlr
noncomputable def c2774trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3c3c30ccc30f0cfc3
noncomputable def c2774trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c2774trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2774trrl c2774trrr
noncomputable def c2774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2774trl c2774trr
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2774t⟩
theorem c2774tlll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlll.values = true := by
  decide +kernel
theorem c2774tllr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tllr.values = true := by
  decide +kernel
theorem c2774tll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c2774tlll c2774tllr (by decide +kernel) c2774tlll_closed c2774tllr_closed
theorem c2774tlrl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlrl.values = true := by
  decide +kernel
theorem c2774tlrr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlrr.values = true := by
  decide +kernel
theorem c2774tlr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2774tlrl c2774tlrr (by decide +kernel) c2774tlrl_closed c2774tlrr_closed
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2774tll c2774tlr (by decide +kernel) c2774tll_closed c2774tlr_closed
theorem c2774trll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trll.values = true := by
  decide +kernel
theorem c2774trlr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trlr.values = true := by
  decide +kernel
theorem c2774trl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2774trll c2774trlr (by decide +kernel) c2774trll_closed c2774trlr_closed
theorem c2774trrl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trrl.values = true := by
  decide +kernel
theorem c2774trrr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trrr.values = true := by
  decide +kernel
theorem c2774trr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2774trrl c2774trrr (by decide +kernel) c2774trrl_closed c2774trrr_closed
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2774trl c2774trr (by decide +kernel) c2774trl_closed c2774trr_closed
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
