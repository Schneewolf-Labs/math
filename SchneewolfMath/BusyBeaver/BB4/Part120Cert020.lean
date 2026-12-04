import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1988M : Machine 4 := unpackMachine4 3628913397
noncomputable def c1988tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x10970c0073cf51b0425c30f3cf3d46c0045ca1cf3cf4990011728f3cf3d26410970c00000751b000001073d28525c0000043cf4a1497000000001d4443000000000000000c00000001285244300000004000007509001172800073d264
noncomputable def c1988tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x425c3cf4a1312401097000001cc510045ca1cf3d46514011728f3cf5194500425c1cf4a1312400001075117d7250000043d445f5c9400000214910c4010001093cf5117dc000000000000c4010000001d44431004011728000751945
noncomputable def c1988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 72843136360304) c1988tll c1988tlr
noncomputable def c1988trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1173cf3d284ac0109700007511330000003d2852444c0000000007511130001170073d284ac425c30f3cf49b860001090000001c0c425c30000001b1e0000044a1491243800001001d44490e10970c0073d26e18970c6c000000703
noncomputable def c1988trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x11700751129fc00045cf3d444a7f1172990073cf3d4c45ca6473cf3cf531172993cf3cf3d4c970c6c73cf3cf4b25c31b3cf3cf3d2c000424000751c4700425c3cf3d444cc000424f4a149c4725c31b0001cf3d2c45ca6400001cf53
noncomputable def c1988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4669656970629427) c1988trl c1988trr
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1099511630094) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 6 0x3cf4a11cf4a13cf3d41cf3d40001d43d28523cf3d20073d23cf5110075114a14913cf3cf1cf3cf0073cf0001cf000007000000), (unpackWindows 7 4 6 0x425c00011710970c0045ca000109000004000000), c1988t⟩
theorem c1988tll_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988tll.values = true := by
  decide +kernel
theorem c1988tlr_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988tlr.values = true := by
  decide +kernel
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 72843136360304) c1988tll c1988tlr (by decide +kernel) c1988tll_closed c1988tlr_closed
theorem c1988trl_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988trl.values = true := by
  decide +kernel
theorem c1988trr_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988trr.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4669656970629427) c1988trl c1988trr (by decide +kernel) c1988trl_closed c1988trr_closed
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 3) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1099511630094) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 3628929397
noncomputable def c1989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11748a7b20045a529ec8011714a7b2000047b7790000000006000001e9118000009edde400020007a2c
noncomputable def c1989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22f4001d944002453dbad000948f6eb400076ef20101167a47ba000000032010001488c804002253dbad
noncomputable def c1989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625108281956) c1989tll c1989tlr
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11748f657c045a53d95f011714f657c8bd00f48b3d3320000e0c00000f4893011603d351c00247b75be5e98000327800227b75be000800016388b945294f522e548a53d48b91e914f500087a456380458000383
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599455339765) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa47b14f529ec7b74f6e03d0f48d2298a5294a40038000), (unpackWindows 5 3 5 0x117a5e98022c0020000), c1989t⟩
theorem c1989tll_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tll.values = true := by
  decide +kernel
theorem c1989tlr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tlr.values = true := by
  decide +kernel
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625108281956) c1989tll c1989tlr (by decide +kernel) c1989tll_closed c1989tlr_closed
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599455339765) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 3628937397
noncomputable def c1990tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x105623cf3cf595004158801cf3d6540105621cf3cf595000001000001d6240000000000000c0000000001d64c3000000005935930c0004158800073d654
noncomputable def c1990tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3100400042401d64e1780001093cf59385e0425e3073cf3d6740000103cf5935950425e3000001d67410978c0073cf59d0425e30f3cf3d674
noncomputable def c1990tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4429141300820) c1990tlll c1990tllr
noncomputable def c1990tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x40075932438010978f3d64cc59000004000000243801097800001cc5901054a1cf3d66d34041528f3cf59b4d00425e1cf5933164041528000759b4d0004151cf59b88a4001054f3d66e2290000043d64e1649400000135930c401000000593859404400001075938592500041500759b88a404152801cf59b4d
noncomputable def c1990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 31561139201) c1990tll c1990tlr
noncomputable def c1990trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x105620073d655b8000040f593855660105620001d655b8425e30f3cf59d4e10978c0000007478425e3001cf59d4e10978c1cf3d67538000040759385566
noncomputable def c1990trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3d64d64d0c01097873cf5933300425e3cf3d64ccc0000000007593130105623cf3d655b800042400000070325e31d0000001c0c010978000759333
noncomputable def c1990trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 18393211352749422) c1990trll c1990trlr
noncomputable def c1990trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x4153cf3d64e2c00105401cf5938b0004151cf3d64e2c00105473d64ca8725e31d3cf3cf3d6c00105401d64ca870004153cf5932a1c978c7473cf3cf5b25e31d0073cf3d6d05625473cf3cf5b25e31d0001cf3d6c000424f59359e4f4158950000073d6d05625400073cf5b4158950073cf3d6d056254f3cf3cf5b
noncomputable def c1990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 72842653048399) c1990trl c1990trr
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1195299358990) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 6 0x3d64e11d64e13d64d63cf3d61cf3d60073d60001d65935933cf5931cf5930075933cf3cf1cf3cf0073cf0001cf000007000000), (unpackWindows 8 4 6 0x1056200425e00041500001010978c000109000004000000), c1990t⟩
theorem c1990tlll_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990tlll.values = true := by
  decide +kernel
theorem c1990tllr_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990tllr.values = true := by
  decide +kernel
theorem c1990tll_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4429141300820) c1990tlll c1990tllr (by decide +kernel) c1990tlll_closed c1990tllr_closed
theorem c1990tlr_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990tlr.values = true := by
  decide +kernel
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 31561139201) c1990tll c1990tlr (by decide +kernel) c1990tll_closed c1990tlr_closed
theorem c1990trll_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990trll.values = true := by
  decide +kernel
theorem c1990trlr_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990trlr.values = true := by
  decide +kernel
theorem c1990trl_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 18393211352749422) c1990trll c1990trlr (by decide +kernel) c1990trll_closed c1990trlr_closed
theorem c1990trr_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990trr.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 72842653048399) c1990trl c1990trr (by decide +kernel) c1990trl_closed c1990trr_closed
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 3) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1195299358990) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 3628953397
noncomputable def c1991tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2dc30f26151b0b70c0001d46c6d230f26151b1c31b7d73df4870c6e150f7d21231b7d73df486d230000751b1c31b1d43df4800011f46150b1231b1d43df4800001f5cf0c0000000000030000000750f0c0000008543c30000010000750b1231b8543df48
noncomputable def c1991tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc6d22615193d0001173df5cb4c6d20075193d0000173c3100400000000c4010000143c31004000450f7d72d0042e150f7dc0b70c5d98546c0042c750f7dc0b70c5198546c2dc31f46151b1b48c5198546c6d231766151b0010b7d73df70
noncomputable def c1991tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479990463878252) c1991tlll c1991tllr
noncomputable def c1991tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc6d25cf7d15d31b4943df457442dc50f7d15d31b4976613144c6d251984c5110b714661314442dc5d984c5131b49f4613144c6d23c984c5110b70f2613144c6d20001cc5131b49985464f4c6d23df5d93d10b700007314442dc7d184c51
noncomputable def c1991tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xb70c50f25b862dc3000006c79b48c50f25b8600011f5cf2c3800041d43cb0e00012150f2c39b48c00001b1e31b49f5cf25f4c6d21d43c97d31b4a150f25f5b48c5cf7d76d6d23143df5db4b70c50f7d76d2dc3173df5db4000400000b0e
noncomputable def c1991tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73514219983197) c1991tlrl c1991tlrr
noncomputable def c1991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218606421219645) c1991tll c1991tlr
noncomputable def c1991trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x3df5cf130000001d43c4c000046150f1348c6c00001c0cb70c7d765b860042c00001c0dc31b000007032dc3215196e18b70c1d465b866d23215196e18b70c3df45b862dc3173c96e19b48c3df45b866d23075196e19b48c7d765b86
noncomputable def c1991trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x42dc3df5cf3310b7198543cccc6d23df5cf3310b7118543ccc42dc26150f3331b4918543cccc6d266150f3310b7001d43ccdc31b7d73d22731b4801d43ccdc31b8543d22770c6c750f489d231b8543d22748c6df5cf489cc6d226150f33
noncomputable def c1991trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320074338783783) c1991trll c1991trlr
noncomputable def c1991trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1231b1d46614b48c6cf7d1852dc31b3df4614b48c6d73c9852d231b50f2614b70c6d43c9852dc31b5cf2614b48c6d73df491d231b50f7d24770c6d43df491c010b66151c3f0042c985470fc010b46151c3f0042cf7d770fdc31b5cf7d247
noncomputable def c1991trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x10b3df4617348c6cf7d7499dc31b3df5d26748c6d9854499d231b4615126770c6d1854499dc31b6615126748c6c9854499d231b0075126770c6c01d4499d231b7d76614b48c6e1519852dc31b8546614b70c6df5d9852dc31b26151267
noncomputable def c1991trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 495996199395659) c1991trrl c1991trrr
noncomputable def c1991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146763942975) c1991trl c1991trr
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479989924518790) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 6 0x5d98546617d184f2615cf7d43df7d76615191d464f7d76615118542615001d43df45f5cf8543c750f5cf2543c90001c0000), (unpackWindows 9 3 6 0x42dc70c6d231b31b48b70c6d230010b000100000), c1991t⟩
theorem c1991tlll_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tlll.values = true := by
  decide +kernel
theorem c1991tllr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tllr.values = true := by
  decide +kernel
theorem c1991tll_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479990463878252) c1991tlll c1991tllr (by decide +kernel) c1991tlll_closed c1991tllr_closed
theorem c1991tlrl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tlrl.values = true := by
  decide +kernel
theorem c1991tlrr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tlrr.values = true := by
  decide +kernel
theorem c1991tlr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73514219983197) c1991tlrl c1991tlrr (by decide +kernel) c1991tlrl_closed c1991tlrr_closed
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218606421219645) c1991tll c1991tlr (by decide +kernel) c1991tll_closed c1991tlr_closed
theorem c1991trll_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trll.values = true := by
  decide +kernel
theorem c1991trlr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trlr.values = true := by
  decide +kernel
theorem c1991trl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320074338783783) c1991trll c1991trlr (by decide +kernel) c1991trll_closed c1991trlr_closed
theorem c1991trrl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trrl.values = true := by
  decide +kernel
theorem c1991trrr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trrr.values = true := by
  decide +kernel
theorem c1991trr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 495996199395659) c1991trrl c1991trrr (by decide +kernel) c1991trrl_closed c1991trrr_closed
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146763942975) c1991trl c1991trr (by decide +kernel) c1991trl_closed c1991trr_closed
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479989924518790) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 4909441397
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb2e80000c0a8ca0000302659604c6d440458131b515d9604c6d457460131b510000000c8068ca0009898000800264b08ba000989800000000600000264f180b2e8002626000049e3201
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17460000a27011604ca8fd7658000a270116000120c00001327936596000289c8ba000964a5d0c000120ecbb00095c60008993d6388bb00095c6a32c00257199430000483
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x264993c0048000), (unpackWindows 12 3 5 0xa32d65d88bb5194b2e845d174632cb5d96022c0020000), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 4909921397
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000800c100f043001000c00cf0003303301
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c03330c03c0cfe33308003e003f83033
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 4910081397
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30308c0020c00833020333000c1000c00cf00033003c1
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f00ccc33330c03c0cfe000f80c3e003f83033
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 4910241397
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030803c1300080ccc000c00cf00033000c1
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c33330c03c3033000f800fe033f80333
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 4910881397
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28e5800099e4d1600026780021e0d48e0001068c804002000048e7396000267a8e5800784c4d16001e1300020007824000000006000001e0d1807396001e1300000003201
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226803c1cbc04480f0a37739c03c1cbe8e700f072f4d1c03c1cbdcb98000383a2e60000e0c89a00075c2a39c001d70934700075c201120000e0c00000f0693
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153969090) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e078340038000), (unpackWindows 10 3 5 0x89a268ea39ce739345d1cb739602240020000), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153969090) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 4911041397
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2333c800c100f04c032303300ccc000c00cf000330cccc
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300fcc0cc0333003f80cfe0c0cc3333
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 4911521397
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf2300c8c0f20cf0730c100f0733c1003040ccc3333000cc000c00cf03033030c1
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3333ccccf300fcc0ccccfe0c0ccc0fe300f800fe033f80333
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 4911681397
noncomputable def c1999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cb30f2300c800c100f04c0f230f300ccc3333000cc000c00cf030330cfcc
noncomputable def c1999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f8ccfe003f8c33e33cf8c0fe000f83ff2cffcb33f230fc833f233fc8c03e
noncomputable def c1999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1999tll c1999tlr
noncomputable def c1999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfcf3ff3cc3cc3f33cfccf3cf30cccf303300ccccffe30ff80ffe0c0cf3333
noncomputable def c1999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cf0f33f3ccfccf3f3f0f0c33f330fcc03c330f0fc3f30cf
noncomputable def c1999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c1999trl c1999trr
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1999t⟩
theorem c1999tll_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tll.values = true := by
  decide +kernel
theorem c1999tlr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tlr.values = true := by
  decide +kernel
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1999tll c1999tlr (by decide +kernel) c1999tll_closed c1999tlr_closed
theorem c1999trl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trl.values = true := by
  decide +kernel
theorem c1999trr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trr.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c1999trl c1999trr (by decide +kernel) c1999trl_closed c1999trr_closed
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 4911841397
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc8cff2300c8c0f2333c80fcc0030400cc000c00cf000f3003c1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c33f30ffcc300f00ccc0f33003f80cfe0c0cc30f3
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 15148865397
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c10f300ccf333fccf033cf0ffc3f3000c3c3003c3f0c
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fccf33fccf3f0ccc3fe30cc33e3f3403e03f8f33
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 15148945397
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c10f300ccf333fccf033cf0ffc3f3000c3c3003c3f0c
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fccf33fccf3f0ccc3fe30cc33e3ff403e03f8f33
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 16428801397
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x126a6b5ad854226ea6b5ad8540126a3b5ad8540126a01dad854226ea01dad854226ea3b5ad854226ea00007854000043b60fc4c000046b60fc4c0000083f0f18000000000001800000001e0f18000004000078240126a000ed854
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x483f0f48e226ea00000a9e000040000048e000936b60f561011376b60f5610000401e0f48e000933b60f56101137000075410009301e0f561000003c1e3201000896b60fc5c0000000003201000007e1e3201011373b60f561
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 588442041436) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1137000f07ab0009301db07ab000043c1f89a700000000f0793000006c1f8793000046c1f89a700089000003830126a6b5b0abe226ea6b5b0abe0126a3b5b0abe0126a01db0abe226ea01db0abe226ea3b5b0abe4dd5500000383
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x24d556b5ad6c34dd556b5ad6c324d553b5ad6c324d5501dad6c34dd5501dad6c34dd553b5ad6c324d55000ed6c3000896c1f8bbf24d55000076c3011376b5b07ab011373b5b07ab000936b5b07ab00089000f0bbf4dd55000ed6c3
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 632356013995) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 20246476819134) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x6c1f86b5b03b5b001db0000f083f0f6b60f3b60f01e0f6b5ad3b5ad01dad000ed0000700000), (unpackWindows 7 4 5 0x113700093226ea0126a000890000400000), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 588442041436) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 632356013995) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 3) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 20246476819134) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 17708961397
noncomputable def c2004tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0033c3c330000c3c030f30c3cf30
noncomputable def c2004tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c30c30cf0c30cc0cf3fc0c00cf0033cc0c
noncomputable def c2004tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c2004tllll c2004tlllr
noncomputable def c2004tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3333f0cc0333330cc00333c0cc0c330f0cc
noncomputable def c2004tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff33f3ccf3f33c3cccf330fcccff330f3cc
noncomputable def c2004tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c2004tllrl c2004tllrr
noncomputable def c2004tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c2004tlll c2004tllr
noncomputable def c2004tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0403c13cf04fcc100304f0c1fc307fcc1
noncomputable def c2004tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc08f302fcc08fc02fff04f002fc00bfc02
noncomputable def c2004tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c2004tlrll c2004tlrlr
noncomputable def c2004tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30b3cc23f30bf0c20c30b30c23c3083cc2
noncomputable def c2004tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f8f03efc0f8003efcf08ffc2fff0bc03e
noncomputable def c2004tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c2004tlrrl c2004tlrrr
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c2004tlrl c2004tlrr
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c2004tll c2004tlr
noncomputable def c2004trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfbcf3e3fcf8f33e3f0fbfc3ef0cfbf33e
noncomputable def c2004trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff8fcfeff3f80cfef03f8f0fefc3fbccfe
noncomputable def c2004trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2004trlll c2004trllr
noncomputable def c2004trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cf30333c0cffffefcffbcffe3fff83033
noncomputable def c2004trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccf33333cccc0333cf0ccfc33ff0cc3333
noncomputable def c2004trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2004trlrl c2004trlrr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2004trll c2004trlr
noncomputable def c2004trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcf3cf3ff3cf30f3cfcccff33ffccff0f3
noncomputable def c2004trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0fc3c3fcf0ff303fcffcffff30c0fff03f
noncomputable def c2004trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2004trrll c2004trrlr
noncomputable def c2004trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3f3fcfcfcf33ff0cfc333fcccfff33f
noncomputable def c2004trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff3ffcfffffcffcc3fff0ffcf3ff33ff
noncomputable def c2004trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261951) c2004trrrl c2004trrrr
noncomputable def c2004trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 831) c2004trrl c2004trrr
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3f00), c2004t⟩
theorem c2004tllll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tllll.values = true := by
  decide +kernel
theorem c2004tlllr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlllr.values = true := by
  decide +kernel
theorem c2004tlll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c2004tllll c2004tlllr (by decide +kernel) c2004tllll_closed c2004tlllr_closed
theorem c2004tllrl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tllrl.values = true := by
  decide +kernel
theorem c2004tllrr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tllrr.values = true := by
  decide +kernel
theorem c2004tllr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c2004tllrl c2004tllrr (by decide +kernel) c2004tllrl_closed c2004tllrr_closed
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c2004tlll c2004tllr (by decide +kernel) c2004tlll_closed c2004tllr_closed
theorem c2004tlrll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlrll.values = true := by
  decide +kernel
theorem c2004tlrlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlrlr.values = true := by
  decide +kernel
theorem c2004tlrl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c2004tlrll c2004tlrlr (by decide +kernel) c2004tlrll_closed c2004tlrlr_closed
theorem c2004tlrrl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlrrl.values = true := by
  decide +kernel
theorem c2004tlrrr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlrrr.values = true := by
  decide +kernel
theorem c2004tlrr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c2004tlrrl c2004tlrrr (by decide +kernel) c2004tlrrl_closed c2004tlrrr_closed
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c2004tlrl c2004tlrr (by decide +kernel) c2004tlrl_closed c2004tlrr_closed
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trlll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trlll.values = true := by
  decide +kernel
theorem c2004trllr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trllr.values = true := by
  decide +kernel
theorem c2004trll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2004trlll c2004trllr (by decide +kernel) c2004trlll_closed c2004trllr_closed
theorem c2004trlrl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trlrl.values = true := by
  decide +kernel
theorem c2004trlrr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trlrr.values = true := by
  decide +kernel
theorem c2004trlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2004trlrl c2004trlrr (by decide +kernel) c2004trlrl_closed c2004trlrr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2004trll c2004trlr (by decide +kernel) c2004trll_closed c2004trlr_closed
theorem c2004trrll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trrll.values = true := by
  decide +kernel
theorem c2004trrlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trrlr.values = true := by
  decide +kernel
theorem c2004trrl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2004trrll c2004trrlr (by decide +kernel) c2004trrll_closed c2004trrlr_closed
theorem c2004trrrl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trrrl.values = true := by
  decide +kernel
theorem c2004trrrr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trrrr.values = true := by
  decide +kernel
theorem c2004trrr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261951) c2004trrrl c2004trrrr (by decide +kernel) c2004trrrl_closed c2004trrrr_closed
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 831) c2004trrl c2004trrr (by decide +kernel) c2004trrl_closed c2004trrr_closed
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 17709281397
noncomputable def c2005tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x139535ad95c011279475913951dad95c4e5403b65709551dad95c2554d6b65700023651d544e54001e570000474f180000000006000001e4f1800008001e49095500ed95c
noncomputable def c2005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e5476caf1895535b2bc6255403caf1939500f2bc6255476caf180021e4f48e00091d3d23800069e32010000000c80400049e3201000800012393950000b9e
noncomputable def c2005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18444787044) c2005tll c2005tlr
noncomputable def c2005trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x227203ca2ac04a9db28ab000003c9e4c0004a3a793000928eaa9c89cb65156a01120000e0c89c9e5156a2272001d52804a9e5156a012ad9455ab2ab8000383
noncomputable def c2005trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaaed6b5b2f2abb5ad6cbcaae03b5b2eaab9dad6cbcaae76b5b2eaab80076cbcaae001db2c04480f2cbf012ad6ca2ac89cb5b28ab011328eb2feaab80ed6cb
noncomputable def c2005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591797102763) c2005trl c2005trr
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345723247558) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4a3a6b6476c807936513ca31d3cf27b5ad3b5a03b40038000), (unpackWindows 7 3 5 0x44e404aa72a255402240020000), c2005t⟩
theorem c2005tll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tll.values = true := by
  decide +kernel
theorem c2005tlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlr.values = true := by
  decide +kernel
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18444787044) c2005tll c2005tlr (by decide +kernel) c2005tll_closed c2005tlr_closed
theorem c2005trl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trl.values = true := by
  decide +kernel
theorem c2005trr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005trr.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591797102763) c2005trl c2005trr (by decide +kernel) c2005trl_closed c2005trr_closed
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345723247558) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 17709761397
noncomputable def c2006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f30cccfc300ccf333c0c0c3000c00c00f03030f0c
noncomputable def c2006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3ef308fc2ff08f02fc08c0203043c1f008cc2
noncomputable def c2006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2006tll c2006tlr
noncomputable def c2006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf3f0cc3333ccfffe00cfcfefcf80fe0ff8c33
noncomputable def c2006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3fcfff330fcf3f
noncomputable def c2006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2006trl c2006trr
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tll_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tll.values = true := by
  decide +kernel
theorem c2006tlr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tlr.values = true := by
  decide +kernel
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2006tll c2006tlr (by decide +kernel) c2006tll_closed c2006tlr_closed
theorem c2006trl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006trl.values = true := by
  decide +kernel
theorem c2006trr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006trr.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2006trl c2006trr (by decide +kernel) c2006trl_closed c2006trr_closed
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 17710081397
noncomputable def c2007tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f008fccff300c13333ccc00c00f003303cc
noncomputable def c2007tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3eff0803e330bcc23f08c3e
noncomputable def c2007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2007tll c2007tlr
noncomputable def c2007trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc33f3f83fefff8333
noncomputable def c2007trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c2007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2007trl c2007trr
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2007t⟩
theorem c2007tll_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tll.values = true := by
  decide +kernel
theorem c2007tlr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tlr.values = true := by
  decide +kernel
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2007tll c2007tlr (by decide +kernel) c2007tll_closed c2007tlr_closed
theorem c2007trl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007trl.values = true := by
  decide +kernel
theorem c2007trr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007trr.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2007trl c2007trr (by decide +kernel) c2007trl_closed c2007trr_closed
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 17710241397
noncomputable def c2008tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c2008tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3e3f0bfc2fc08cc2f30803e
noncomputable def c2008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2008tll c2008tlr
noncomputable def c2008trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf3f0cc3330ffbffe30ccf33
noncomputable def c2008trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2008trl c2008trr
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2008t⟩
theorem c2008tll_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tll.values = true := by
  decide +kernel
theorem c2008tlr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tlr.values = true := by
  decide +kernel
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2008tll c2008tlr (by decide +kernel) c2008tll_closed c2008tlr_closed
theorem c2008trl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008trl.values = true := by
  decide +kernel
theorem c2008trr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008trr.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2008trl c2008trr (by decide +kernel) c2008trl_closed c2008trr_closed
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 17710881397
noncomputable def c2009tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c2009tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3e3fcbff2fcc8cf2f3c803e
noncomputable def c2009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2009tll c2009tlr
noncomputable def c2009trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf3f0cc3330ffbffe30ccf33
noncomputable def c2009trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2009trl c2009trr
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2009t⟩
theorem c2009tll_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tll.values = true := by
  decide +kernel
theorem c2009tlr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tlr.values = true := by
  decide +kernel
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2009tll c2009tlr (by decide +kernel) c2009tll_closed c2009tlr_closed
theorem c2009trl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trl.values = true := by
  decide +kernel
theorem c2009trr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trr.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2009trl c2009trr (by decide +kernel) c2009trl_closed c2009trr_closed
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 17711041397
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3e3fcbff2fcc8cf2f3c803e
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf3f0cc3330ffbffe30ccf33
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 17711361397
noncomputable def c2011tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c2011tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3e3fcbff2fcc8cf2f3c803e
noncomputable def c2011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2011tll c2011tlr
noncomputable def c2011trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf3f0cc3330ffbffe30ccf33
noncomputable def c2011trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2011trl c2011trr
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tll_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tll.values = true := by
  decide +kernel
theorem c2011tlr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tlr.values = true := by
  decide +kernel
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2011tll c2011tlr (by decide +kernel) c2011tll_closed c2011tlr_closed
theorem c2011trl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trl.values = true := by
  decide +kernel
theorem c2011trr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trr.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2011trl c2011trr (by decide +kernel) c2011trl_closed c2011trr_closed
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 17711681397
noncomputable def c2012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0c8fccff300c13333ccc00c00f003303cc
noncomputable def c2012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833efcf80feffc803e33cbcf23fcbc3e
noncomputable def c2012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2012tll c2012tlr
noncomputable def c2012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c2012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c2012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2012trl c2012trr
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tll_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tll.values = true := by
  decide +kernel
theorem c2012tlr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tlr.values = true := by
  decide +kernel
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2012tll c2012tlr (by decide +kernel) c2012tll_closed c2012tlr_closed
theorem c2012trl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012trl.values = true := by
  decide +kernel
theorem c2012trr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012trr.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2012trl c2012trr (by decide +kernel) c2012trl_closed c2012trr_closed
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 17711841397
noncomputable def c2013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0c8fccff300c13333ccc00c00f003303cc
noncomputable def c2013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833efcf80feffc803e33cbcf23fcbc3e
noncomputable def c2013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2013tll c2013tlr
noncomputable def c2013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf33fccf33fccccf330cfc330ff8ffefff8333
noncomputable def c2013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3f30ffc3f0cfccff
noncomputable def c2013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2013trl c2013trr
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2013t⟩
theorem c2013tll_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tll.values = true := by
  decide +kernel
theorem c2013tlr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tlr.values = true := by
  decide +kernel
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2013tll c2013tlr (by decide +kernel) c2013tll_closed c2013tlr_closed
theorem c2013trl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013trl.values = true := by
  decide +kernel
theorem c2013trr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013trr.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2013trl c2013trr (by decide +kernel) c2013trl_closed c2013trr_closed
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 18988801397
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3fe30cc33e0f0403e03fbfcc0f30fcc333003003c00ccf3300c1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf33ccff33f3cfc3f
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
