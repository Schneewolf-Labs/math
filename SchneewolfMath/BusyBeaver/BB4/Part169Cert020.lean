import SchneewolfMath.BusyBeaver.BB4Partition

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
