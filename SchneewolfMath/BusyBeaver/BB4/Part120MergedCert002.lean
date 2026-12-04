import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2015M : Machine 4 := unpackMachine4 22828817397
noncomputable def c2015tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49a320124287935fa210a1e4d7e80000000c8069a5000795c000000006000001e4d1800008001e49004a1e4d7e8
noncomputable def c2015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x242126be14400249af851012126be14494d0007549012079668949081e59a258420796689614d0007549
noncomputable def c2015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568695333) c2015tll c2015tlr
noncomputable def c2015trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x242079352fa9a50000b9e012079352f8002000048e012803cb59490a00f2d65842803cb5940021e4d48e
noncomputable def c2015trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x841203cb2dc04480f2cb7241203cb2dc94d00f26ab01120000e0f4ab8000383000003c9a4e14d00f26ab
noncomputable def c2015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269921989822) c2015trl c2015trr
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269967480913) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e479340038000), (unpackWindows 11 3 5 0x10a6894d421424280252108121001214d280020000), c2015t⟩
theorem c2015tll_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tll.values = true := by
  decide +kernel
theorem c2015tlr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlr.values = true := by
  decide +kernel
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568695333) c2015tll c2015tlr (by decide +kernel) c2015tll_closed c2015tlr_closed
theorem c2015trl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trl.values = true := by
  decide +kernel
theorem c2015trr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trr.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269921989822) c2015trl c2015trr (by decide +kernel) c2015trl_closed c2015trr_closed
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269967480913) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 22828897397
noncomputable def c2016tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc4010000164431004000e5913568400464d59149f1f2993564527c65f39644d5a1197ca0001d66c00464759149f00000356443000000000000c0000001d6443000001000075891f2991d64527c
noncomputable def c2016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1f29900759f750046513567dd597ca3567596d2997d644d296597ca1d67596d0046401d67dd4465f0001ca592997c00072964465f45254e2900010759d64940004356759252997d149538a4465f59134a59
noncomputable def c2016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1160072721) c2016tll c2016tlr
noncomputable def c2016trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x465f0075912b2997c01d644adf29b0000070365f39645285580109000007030000001d6444d97ca1d645b3665f28d5916cd800043564490e000100000243800041d64490e65f2800006c78000e5914a156
noncomputable def c2016trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x116452559d97ca591495677ce847591352c03a135644d4b7ce84d591352c010944d59d477ca6d1356751c010900759d471197d135644eca65f44d5913b7ca6c01d6751c03a11d644d4b
noncomputable def c2016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1154847035) c2016trl c2016trr
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548215075479413) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x44d5801d659148d5911d645644d0001c0000), (unpackWindows 9 3 6 0xa65f1197df2990046597ce0003997ca000100000), c2016t⟩
theorem c2016tll_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tll.values = true := by
  decide +kernel
theorem c2016tlr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tlr.values = true := by
  decide +kernel
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1160072721) c2016tll c2016tlr (by decide +kernel) c2016tll_closed c2016tlr_closed
theorem c2016trl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016trl.values = true := by
  decide +kernel
theorem c2016trr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016trr.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1154847035) c2016trl c2016trr (by decide +kernel) c2016trl_closed c2016trr_closed
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548215075479413) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 1068849437
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf30cfbfcd00f8c330f34ccdf337ffc0ff0ffc0304fcd
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 1069177437
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0cc030d0c3340302003f00c01000c0f0300c0f000c1
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 1069337437
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf830330c3340302003080c0100304303c000c0f030003f0030d
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1069817437
noncomputable def c2020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c2020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2020tll c2020tlr
noncomputable def c2020trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c2020trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e000830200f8c33
noncomputable def c2020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2020trl c2020trr
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tll_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tll.values = true := by
  decide +kernel
theorem c2020tlr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tlr.values = true := by
  decide +kernel
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2020tll c2020tlr (by decide +kernel) c2020tll_closed c2020tlr_closed
theorem c2020trl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020trl.values = true := by
  decide +kernel
theorem c2020trr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020trr.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2020trl c2020trr (by decide +kernel) c2020trl_closed c2020trr_closed
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1070777437
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c3040c010f0073c01cc0f000fc000c0f0300c0f0c0fc
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc003e300f83033cc334033200c34c30d0c334c332
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 1070937437
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x31e352a0f58f78d4a83d0000a8418c4000000320100003529844000421063163de001e691ef98000a9c0008001e691f3a80001800000000060093a800018001260002a71ef780079a4
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7c21083d000801a95340c7c21083d7bdea8420f4006421083d63df08420f40062a1083d031ea8420f58f7a95083d0018a5420f40c7a95083d7bdea5420f58f7aa1083d
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036014141) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63de3529f09ef78d4a7c27bde01a9ea8006006a7aa63de01a9ea80c78d4a7c2031e000dea98f7800048e7bde0001239ef980035557bde01a9534049800355500080001239ef780037aa
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4480003837bd20000e0d8f7c2107c200190841f080c7c2107c27bdf0841f080c7aa107c263dea841f09ef7a9507c2031ea541f098f7a9507c20018a841f09ef7aa107c2
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1653934018) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715705652557) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1084150829501a9401a80018000), (unpackWindows 8 3 5 0x7be6024def7b1ef031e00300020000), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036014141) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1653934018) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715705652557) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 1071097437
noncomputable def c2023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c2023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2023tll c2023tlr
noncomputable def c2023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c2023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e00c833200f8c33
noncomputable def c2023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2023trl c2023trr
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tll_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tll.values = true := by
  decide +kernel
theorem c2023tlr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tlr.values = true := by
  decide +kernel
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2023tll c2023tlr (by decide +kernel) c2023tll_closed c2023tlr_closed
theorem c2023trl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023trl.values = true := by
  decide +kernel
theorem c2023trr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023trr.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2023trl c2023trr (by decide +kernel) c2023trl_closed c2023trr_closed
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 1071577437
noncomputable def c2024tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2024tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c2024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2024tll c2024tlr
noncomputable def c2024trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c2024trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e00c833200f8c33
noncomputable def c2024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2024trl c2024trr
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tll.values = true := by
  decide +kernel
theorem c2024tlr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlr.values = true := by
  decide +kernel
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2024tll c2024tlr (by decide +kernel) c2024tll_closed c2024tlr_closed
theorem c2024trl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trl.values = true := by
  decide +kernel
theorem c2024trr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trr.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2024trl c2024trr (by decide +kernel) c2024trl_closed c2024trr_closed
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 1071737437
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010304ffc33f3cfc0ff3ffc
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff37f0df03430d3c34ccd
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e03c83f200f8c33
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 1068865437
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cc33e3337ccd00f8f3e
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 3628873437
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333403e30cc0fc00c3c3030f00c1
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 16428873437
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33fc0f8ccd00f8c33c3070fc0304c3c00c3c3003f0cc1
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1070337437
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03e30cfcfdf0f4cfdc00bc0133f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1071457437
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040fcf007cf000c3c3033c0c3c
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f8ffd33f7cfd0ff7ffd
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 1071937437
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300f8c3333cfcfd0307c3d33f7032
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 1068929437
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f3f403e0304ffcfff0cfdf3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 3628937437
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff073fc10c30730c103f0400fc303f0303c000c0f030cc0f000c1
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf30ff83033cc0cc003e300f803fd0c3f730fd30ff403fe
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 4908937437
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc10c3f400c103f043fc1cc0f000fc000c0f0300c0f0c0fc
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3033cc0cc30cf300f803fe00ff4c3fd000f8c3fe
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16428937437
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c3fc003e0c3f403fd00ff800c103f04303c000c0f030003f0f03d
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 17708937437
noncomputable def c2036tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcd58c400057356318be2001e6900000003201000035ad845f198000b9c0008001e69233b80001800000000060093b800018001260002e718f880079a4
noncomputable def c2036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c5f5cd7314002006b5cd031ebcd7315f17af35cc5031f5cd73162f8e6b9abd031e35af31400666b9abd63e2b5e6af62f8ad79abd63e39ae6af5f178d6bcc5
noncomputable def c2036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1658297021) c2036tll c2036tlr
noncomputable def c2036trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63e2b5e5f5a2f8ad797d663e201adeba2f8806b7ae0018b5e5f598f8800048e8be20001239f1980035dd8be201ad73404980035dd00080001238006006b7ae
noncomputable def c2036trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x31f5cd639df17d7358e77c5e35ae39c0c7af358e77c5ebcd639c0c780038af7c5e000e2bc044800038363e39ae5f5a2f8e6b97d67c520000e0c0c78d6b8e7
noncomputable def c2036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1718327254) c2036trl c2036trr
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715974092237) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcd72b5e6b9aaf351ad601ac0018000), (unpackWindows 9 3 5 0x3e33012717c58f8be2f031e00300020000), c2036t⟩
theorem c2036tll_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tll.values = true := by
  decide +kernel
theorem c2036tlr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tlr.values = true := by
  decide +kernel
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1658297021) c2036tll c2036tlr (by decide +kernel) c2036tll_closed c2036tlr_closed
theorem c2036trl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trl.values = true := by
  decide +kernel
theorem c2036trr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trr.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1718327254) c2036trl c2036trr (by decide +kernel) c2036trl_closed c2036trr_closed
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715974092237) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 4908945437
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccccf0ff803ec0fb3fec3070fc0304c3c00c3c3003f0cfd
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 11308945437
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cfd0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cccf3f3cc3fe3ff8f3e00f833efcfbffe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 12588945437
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43c133f7cfd3ff3ffc33f3cfc0ff00c1
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03330ccf330ff8ffe00f833e03fbffe
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 15148945437
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3ff803e0ffbffe33f40fc0304c3c00c3c30f0f3cfd
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 17708945437
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3030f00fc
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fcffe00fbc3e0ffbffe
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 18988945437
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3030f00fc
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffffe00f83fe3ff8c33
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 21548945437
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3333fc3fe33f7cfd00f8ffe
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 24108945437
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff8c3303f00c100c3c3030f0cfd
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 25388945437
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03043c133f4c3c00c3c300fc00fc
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff8c330fcc0ff
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 3628953437
noncomputable def c2046tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fcfc3f3f03c003f030fc03fc0303c000c0f030fc0c0f03c
noncomputable def c2046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d003f7fffc003040fc103ff03ffc0cff0f3fcfcff0fffc
noncomputable def c2046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2046tll c2046tlr
noncomputable def c2046trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3cc003e00ff80ffefc3f4c3fdf03f430fd3c3f4cffd
noncomputable def c2046trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c33cf3cf3ff3cf0ffcc30cf0cfccf3f3fcfcc03cf
noncomputable def c2046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2046trl c2046trr
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2046t⟩
theorem c2046tll_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tll.values = true := by
  decide +kernel
theorem c2046tlr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tlr.values = true := by
  decide +kernel
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2046tll c2046tlr (by decide +kernel) c2046tll_closed c2046tlr_closed
theorem c2046trl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trl.values = true := by
  decide +kernel
theorem c2046trr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trr.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2046trl c2046trr (by decide +kernel) c2046trl_closed c2046trr_closed
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16428953437
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f403e30cc0fc00c3c3030f00c1
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 1070265457
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00803e030403003f0c0d
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 1071865457
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cccf300f8ccdc0cb03ec3073fc03070fc00c00fc0ff0c0d
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 4908833457
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03ec0ccc330304c0d00c0cf003f03cd
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 8748833457
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf83cd3f340cd3034f0d33343fc3fc00fc3cc003030c033033c00c1
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30fc03c30f033cff333cf3f33ccf03330cf333c3cc00f
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 16428833457
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03ec0ccc330304c0d00c0cf003f03cd
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 17708833457
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037cfc03070c103f30fc00c0cf0f3c0cfc
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc33f0cc0ff00f8c3ecf34fcdff37033
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 1069809457
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304c013c043fc03f30fccff033c00f303cccc003030c03303cc333c
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc333ccc33e00fb03eccfb30233370020334cc13034f0dc3370c2
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 1070289457
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303700200f8c0100c003c03f00c1
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 1070609457
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03c00cf0c33c0ccc33330000c3303000cc0003c
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc10c30730c103307300100ff0c3fc0c00400c1
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8cccd0f3373ccd0c33730cd0c037300d303340ccd
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf30c3cf30f30f3cc3033300f8033e30cfb3033
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 1071889457
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300fb03e30ccccdc304cc13037032
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 1070617457
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc043013007c01cc070fc0004c3c00c0c3003f3001
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33c0c80f2c3c80cdc33700dc30400d3034032
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 15148873457
noncomputable def c2059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c030f0000c030303c0c0f0f0
noncomputable def c2059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33403c10c03400fc3cfc03ff03ffc000c1
noncomputable def c2059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2059tll c2059tlr
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc333f03cfc303f03ccc003f00cfc3033003f80cfe0ff3403cd0cf340fcd000f80333
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2059t⟩
theorem c2059tll_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tll.values = true := by
  decide +kernel
theorem c2059tlr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tlr.values = true := by
  decide +kernel
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2059tll c2059tlr (by decide +kernel) c2059tll_closed c2059tlr_closed
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 1070329457
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03e30cfcfdf0f4cfdc0080c1f3f3c0103f0030f0c3c3c33f0c3d
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 1071449457
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304cfcf3f3c01f3c3c3c00c3c3033c00fc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff703200f83fdf0f4cfdf3f4ffd
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 1071929457
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004ffcfff00fc00c3c30f0f03fc
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cf03230f4cfdf3f403e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 1070337457
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f0f700200fbc010304cfc00c00fcf3f0c3d
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 1071457457
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8ffdf3f43fdfff7c3d0304c3d03f003033c3cf0f004cfd
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 1071937457
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cf03233f7cfd00f8c3df0040c13ff003003f03fcfff3c3d
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 2348937457
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f070fc00c303003f00c1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03e30f40fdc3f703e
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 3628953457
noncomputable def c2067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d03ff000c103f0400fc000c003f003fc003fc
noncomputable def c2067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c3fd0cff430fd0c0f400fd303f403fd
noncomputable def c2067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2067tll c2067tlr
noncomputable def c2067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00f30c3cc0ffe0fff4003e00ff83033
noncomputable def c2067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c30cf03fcc3ff30033c03cf
noncomputable def c2067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2067trl c2067trr
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2067t⟩
theorem c2067tll_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tll.values = true := by
  decide +kernel
theorem c2067tlr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tlr.values = true := by
  decide +kernel
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2067tll c2067tlr (by decide +kernel) c2067tll_closed c2067tlr_closed
theorem c2067trl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067trl.values = true := by
  decide +kernel
theorem c2067trr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067trr.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2067trl c2067trr (by decide +kernel) c2067trl_closed c2067trr_closed
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 8748953457
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43fc00c033003f00c1
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 3629441497
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3040fc00c00f0c3c30fc
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0400200fb0fe
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 3629761497
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c03e3304002c0fb00103040fc00c3030c3f30c1
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 3631361497
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040fc00c00f0c3c30fc
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ecf04fc100c80fe
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 4909441497
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040fc00c00f0c3c30fc
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0700200fb0fe
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 4910241497
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c33030403003f3002
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 4911841497
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf30cc03ec0f8cf3c3073fc03070fc00c00fc0ff3032
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 15148865497
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3ff3ffc0304cfcf3f3c3c00c3c3003f03fc
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f30cfc330cf8f3efcf8cf3
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 15148945497
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00c133f40fc00c3c30f0f0cfc
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 16429441497
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0040c1c3040fc00c00f0c3c30fc
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f803330cc03e3f07fc1c0080fe
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 16430241497
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f00f8c33f0cfc010304cfc00c00fcf3f3002
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 3628809537
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10030700c130304c3f0003f003f0000c30030c0fc300fc
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f03fe30ff83033000fb003e0ff073fc13003403fe
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3628849537
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f003f003fc000fc00cc03330000c030300f0c03f30
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c30d33c3400cd03f04c00d03ff000c103304cc0d
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0f3e00ff80ffe000f80c3e33334c3cd33f34033e
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30cf0f33c33cf0f3cc33f30cccc3f330c3cc3ff3
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 3628873537
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e00ff83033003040fc1000c003f0003f0c00d
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 3628889537
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffcccff00ffc30ff0c0fccc3f033fccc0f00ff00ffc003f0000c330300cfc000fc
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0c33c33cf03ff8003e00ff8303303ff4c0fd30ff40fc1cfff000c1300f4cffd
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 3628929537
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f400fc003040fc10cfc00ff0000c030f000fc03ff0
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30330c33c33cf000f803fe30ff40ffd33ff40ffe
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 3628953537
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff400c103f04c03d003f003fc000c003f003fc00ffc
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ff30c33c33cf0c0cc30f3000f803fe03ff833f3
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 4908825537
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cc30cf00ff8003e300f8303303f04c0fc0030433f0000c003f0003f00fcd
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 4908889537
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22dc99a6771ae680f5db8000899a677004580f5db85b9b54cf6e1ae6d533db85b9a03d76e1ae6cd33db8011734cf6e16e6cd33db8000003d62400000000180000134ce24000055338900008001eab0045d533db8
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32015bae03d53b1aeb80f54ec6baf54cd3b004bd5334ec5baf54cd3b004b80f54ec5baf34cd3b1cd70007ae4012f34cd3b1cd71ea99dc00087aa67708b71ea99dc22dc001eb91aebcd334ec
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981899250140) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8b700f56a622dd54cda99cd755336a622dd34cda988b70000c9e735c0003279cd74d336a6735c7aeeed5cd7267bbb522dc7aeeed40021ebbbad00007ac4804002267bbad22dc99eeed4002000058e
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae680077570116001dd5d6e680077575b9a7aa5d3dae6a66974f01167aa5d3dae69ea974f011699a5d3d6ec80003836bb20000e0c00200f55c6000934cd71800255335c601160000e0d6e6a66974f
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859976870) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40309249) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d6a99cd333d5299a40038000), (unpackWindows 7 3 5 0xe6b88b735cd5b9a022c0020000), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981899250140) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859976870) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40309249) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 4908905537
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3fff40fc1f03f000c103ff7f3f0003f033f0000c003f03cfc0c0fc
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0c0cf30330c33c33fe3cffbc03e000f8c03e00ffbf3fe
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 4908929537
noncomputable def c2088tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1133bceee12e480f1ba801131bceee12e4c6f3bb800013bcda4000200078a40000000060000000f169000011bcda4004480f1ba8
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x225d79de6948971e379a5725c78de6940025e779a5000078b48040005e6d2012254001e351c9500078d40000000c8040021e379a5
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298370870200) c2088tll c2088tlr
noncomputable def c2088trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x725d1bcd37889700f14de725c03c537889746f34de000803c52d800246f34b6000800012388950000a9e72540002a780024ef34b6
noncomputable def c2088trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12e4de7774f011278ddd3d2e49e3774f011379ddd3c0448007547725d3bcd37804480003834aaa0000e0d2e48007547
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590372353246) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964778158501) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dcf1bcef38de603c40038000), (unpackWindows 8 3 5 0x725c44b9c95112a4b9202240020000), c2088t⟩
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tll.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlr.values = true := by
  decide +kernel
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298370870200) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trl.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trr.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590372353246) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964778158501) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 10028817537
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e00ff83033003040fc1000c003f0003f0030d
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 15148801537
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fc03ff0f0fc00ff033fc3c0f000fc000c003f003fc030fc
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3fff000c103f040ffe
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 16428809537
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc003f0000c3c0303c3c033f0
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffcf0ff00ffc33ff003fc003f0c0fcf03f0c3fc
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3cf340fcd0ff34f0cd3c3040fc13c03433cd
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033f00f803fe03ffb3033
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 16428833537
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcc0fc0c3f0003f0f0f0000c030f0cc3c003f0
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0373fc10c034cfc1c03040fc1c3f043fc1
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff8003e00ff833cd00f3703cd30f3733cd
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcc0ff0c3fc00ff300cfc0330c0cf00ff
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 16428849537
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fcf00d000f803fe003f000c1000c003f00c0f00fc1
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 16428865537
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c334f3cd03f043ffc00304f00d0cff030fc00ff00ff0000c003f0003f00ffc
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff3ffccf0f33cfcc30ff0c0cc03fe03ff8333e000f8303e0fcf8f033
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 16428889537
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffc3c3f3f03c003f003f0000c3f03003fc3f0fc
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc303300ff80ffe0c3fcf3fd3fff4f03d003040fc13c3f4003e
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 16428913537
noncomputable def c2096tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adb78de2b08969e378ac6ada78de2b0896de378ac0008001e6900021e379a40000000060000000f379000011bcde400025e379a4
noncomputable def c2096tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179bc805ab680078d40000000c8040001e6f2014b571bc6ed16d5c6f1bb44b5603c6ed16d580f1bb401131bc6ed089680078d4
noncomputable def c2096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388818868) c2096tll c2096tlr
noncomputable def c2096trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b6a0000e0c00200f34be00091bcd2f80448000383225b1bc5775ab6c6f15dd6ada0002a7489680f15dd6ada03c5774002000048e
noncomputable def c2096trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x44de376cf5b5778ddb1c04480076cf011278ddb3d6d59e376c74b56001db1d6d580076c74b5678ddb1d2d5de376c7
noncomputable def c2096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1570481636227) c2096trl c2096trr
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590155352733) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6e78de37980f38de203c40038000), (unpackWindows 7 3 5 0xd5b4896adab4b5602240020000), c2096t⟩
theorem c2096tll_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tll.values = true := by
  decide +kernel
theorem c2096tlr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tlr.values = true := by
  decide +kernel
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388818868) c2096tll c2096tlr (by decide +kernel) c2096tll_closed c2096tlr_closed
theorem c2096trl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096trl.values = true := by
  decide +kernel
theorem c2096trr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096trr.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1570481636227) c2096trl c2096trr (by decide +kernel) c2096trl_closed c2096trr_closed
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590155352733) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 16428929537
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f0433fc03ff03ffc003f030fc000c003f003fc003fc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 16428937537
noncomputable def c2098t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30ff00ff4003e00ff80fc13c0f400fc000c003f00030430fd
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2098t⟩
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  decide +kernel
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 16428953537
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003e00ff83033003040fc1000c003f0003f0f03d
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 17708801537
noncomputable def c2100tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adb58d62b08969e358ac6ada78d62b0896d6358ac0008001e2900021e358a40000000060000000f179000011ac5e4000256358a4
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158bc805ab680078cc0000000c8040001e2f2014b571ac6ad16d5c6b1ab44b5603c6ad16d580f1ab401131ac6ad089680078cc
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388818612) c2100tll c2100tlr
noncomputable def c2100trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b660000e0c896c6b15d66adb1ac5758044800038300091ac52f889680f15d6225a0002679ab6800099e000803c52f9ab680f15d6
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5d6356c75b5678d5b1c044d6356c74b5758d5b1c0449e356c70112001db1d2d580076c75b56001db1d2d59e356c7
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1570213200771) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 7 3 5 0xd5b4896adab4b5602240020000), c2100t⟩
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tll.values = true := by
  decide +kernel
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388818612) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trl.values = true := by
  decide +kernel
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1570213200771) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 18988801537
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f03f83fe30cfc3f
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 2348801557
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03e3f0403e03f83c1c304cc1c3f0030c0c00fc03073c1
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 3628961557
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100080fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 3629121557
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e3f0400203f83c103070c1000403003f30fcc0073c1
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 3629281557
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100080fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 3629441557
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3040fc00c00f0c3c30fc
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0400200fb0fe
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 3629761557
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070fc00c303003f3001
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03e3f0400200f80fe
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 3629921557
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e3f0400203f83c103070c1000403003f30fcc0073c1
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 3630081557
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00fcc3f00c1
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03ec008c0200f80fe
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 3630721557
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c00fcc3f0c01
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e3f04032c0c80fe
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 3630881557
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00fcc3f00c1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e00c8c32f0c80fe
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 3631041557
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100c80fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 3631361557
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040fc00c00f0c3c30fc
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ecf04fc100c80fe
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 3631521557
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100c80fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 4908961557
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb00200fb0fecf070c10f070fc00c00fc0304fc1
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 4909121557
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e000b00203fb3c1c3043c1000403003f30fc0304fc1
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 4909281557
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8002c0080fecf070c10f070fc00c00fc0304fc1
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 4909441557
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040fc00c00f0c3c30fc
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0700200fb0fe
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 4909921557
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c3303043c100c00fc3007002
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 4910081557
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c330f0700200c00fc0304c02
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 4910241557
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30cc3c100c00fc0307002
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 4910721557
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc1c0c80fe0f040c1c3070fc00c00fc30073c1
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 4910881557
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c00fcc3f30c1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ec0c8c32f0c80fe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 4911041557
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb03200fb0fecf070c10f070fc00c00fc0304fc1
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 4911521557
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03ec0c803e03fb3c133043c1030403003f30fcc304fc1
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 4911681557
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f073c13f040c100c00fcc3f30c1
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcff8c33303f0fe00fb03e03f83fe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 4911841557
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1c0cb0c10f073c10ff33fc00c00fcc3f00c1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf3303cccf0ffb3fec0f80fec3f8c33
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 15148865557
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ffc03043c103f3cfc00c3c30f0f03fc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff330fccff0ff8c3300f833e03f8cf3
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 15148945557
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe30cc0c10f07c3c00c3c3003f0cfd
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 16428961557
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cc03eff0700203fb3c1c3043c1f00403003f30fc0304fc1
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 16429121557
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00fcc3f3c01
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff04002c0080fe
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 16429281557
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c00fcc3f00c1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff04002c0080fe
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2133M : Machine 4 := unpackMachine4 16429441557
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0040c1c3040fc00c00f0c3c30fc
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f803330cc03e3f07fc1c0080fe
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 16429921557
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330ff00200f80fef0040c100c00fc30043c1
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 16430721557
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c304c0100c00fcc3f3c01
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e3f07fc1c0c80fe
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 16430881557
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c00fcc3f00c1
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ec0c8c32f0c80fe
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 16431041557
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cc03eff0703203fb3c1c3043c1f00403003f30fc0304fc1
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 16431521557
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c304cc1f307c0100c00fcc3f00c1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e3f07fc1c0cb03e
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 17708961557
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c304cc1f3070fc00c303003f00c1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e3f07fc1f00b03e
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 17709121557
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00fcc3f3001
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff04002f0080fe
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 17709281557
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c00fcc3f30c1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e000b002f0080fe
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 17710241557
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc3c100c00fc0307c02
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 17710721557
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c00fcc3f3c01
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff07032f0c80fe
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 17710881557
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc3c100c00fc0307c32
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 17711681557
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe30cfc3200f80c100c00fc0f040fe
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 1069129577
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c20f0803e030400d00c003c03f00cd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 1069137577
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0020f0803e030400d00c00fc00040cd
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 1069145577
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330f0803e030403003f00cd
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 1069169577
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330f340c103340fc00c03300ff03c2
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 1069177577
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300080c20f080c1003400100c00fc0c040cd
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 1069185577
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c200f80cd00c00fc0304302
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 1069217577
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c130f400100c00fcc3f3c01
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffc200fb3c2000b0020f08fc2
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 3629281577
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb3c23f080fe00080c1c3070fc00c00fcc0043c2
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 16429281577
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0c1000bc0100c00fcc3f00c1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ecf08fc2ff080fe
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 4909441577
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c33030403003f03c2
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 17709441577
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83c200fbcfc00c00fc33f00c1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc330ff8ffefffbc33
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 1069761577
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0c10f080fc00c03300ff003e
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 2350241577
noncomputable def c2158tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x98900f17b02270001e29309c00078a4012403c5ec30950000a9c0000000060309500001800001161c60000200078a4
noncomputable def c2158tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2612000f0a400000032010000c38c80538900157e8c62403c5ec089b00f17b026240055fa318900157e8
noncomputable def c2158tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342446704560) c2158tlll c2158tllr
noncomputable def c2158tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c02afc49263078bf12538c1e2fc49c63078bf12489c1e2fc49c612000f0a40021e2fc49013078bf12709c1e2fc49
noncomputable def c2158tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9161d238002000048ec270000123b18c02afc49c2700abf12498c02afc494e300abf1240449e2fc59
noncomputable def c2158tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591634562121) c2158tlrl c2158tlrr
noncomputable def c2158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1341237771305) c2158tll c2158tlr
noncomputable def c2158trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x98c00154be263003c52f938c00f14bec63003c52f804c00f14be261200574a93848015d2ac61200574a889c00f14be
noncomputable def c2158trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x78b0e0c04480003834e120000e0d38480f1662c63000552f804480f1662261203c598b18480f1662
noncomputable def c2158trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1343251109054) c2158trll c2158trlr
noncomputable def c2158trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1300aea49d38c1e2c927c63078b249f09c1e2c927000878b249c04c1e2c927227078b249c98c1e2c927
noncomputable def c2158trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc612000155d3848007547c612001d51f18c02ba927c2700aea49c98c02ba9274e300aea49c9848007547
noncomputable def c2158trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591634606375) c2158trrl c2158trrr
noncomputable def c2158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18419469087) c2158trl c2158trr
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988690) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa80f13c59161c0038000), (unpackWindows 12 3 5 0xc6309c6098c613822700263184a709261202240020000), c2158t⟩
theorem c2158tlll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlll.values = true := by
  decide +kernel
theorem c2158tllr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tllr.values = true := by
  decide +kernel
theorem c2158tll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342446704560) c2158tlll c2158tllr (by decide +kernel) c2158tlll_closed c2158tllr_closed
theorem c2158tlrl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlrl.values = true := by
  decide +kernel
theorem c2158tlrr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlrr.values = true := by
  decide +kernel
theorem c2158tlr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591634562121) c2158tlrl c2158tlrr (by decide +kernel) c2158tlrl_closed c2158tlrr_closed
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1341237771305) c2158tll c2158tlr (by decide +kernel) c2158tll_closed c2158tlr_closed
theorem c2158trll_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trll.values = true := by
  decide +kernel
theorem c2158trlr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trlr.values = true := by
  decide +kernel
theorem c2158trl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1343251109054) c2158trll c2158trlr (by decide +kernel) c2158trll_closed c2158trlr_closed
theorem c2158trrl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trrl.values = true := by
  decide +kernel
theorem c2158trrr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trrr.values = true := by
  decide +kernel
theorem c2158trr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591634606375) c2158trrl c2158trrr (by decide +kernel) c2158trrl_closed c2158trrr_closed
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18419469087) c2158trl c2158trr (by decide +kernel) c2158trl_closed c2158trr_closed
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988690) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 4910241577
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0803c1300080cfc000c00cf0003f000c1
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c3f330c03c3033000f800fe033f80f33
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 17710241577
noncomputable def c2160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c2160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f833efcfbfc2fc0bcc20f0803e
noncomputable def c2160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2160tll c2160tlr
noncomputable def c2160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c2160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2160trl c2160trr
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tll_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tll.values = true := by
  decide +kernel
theorem c2160tlr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tlr.values = true := by
  decide +kernel
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2160tll c2160tlr (by decide +kernel) c2160tll_closed c2160tlr_closed
theorem c2160trl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160trl.values = true := by
  decide +kernel
theorem c2160trr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160trr.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2160trl c2160trr (by decide +kernel) c2160trl_closed c2160trr_closed
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 18990241577
noncomputable def c2161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c2161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff833e0f043c200f80fe
noncomputable def c2161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2161tll c2161tlr
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fccfc330cccf3333ccc3f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tll_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tll.values = true := by
  decide +kernel
theorem c2161tlr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tlr.values = true := by
  decide +kernel
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2161tll c2161tlr (by decide +kernel) c2161tll_closed c2161tlr_closed
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 4910561577
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0c10fcb3f233f3cfc00c00fcc3f00c1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c33333f3fe00fb03e0ff8ffe
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 17710561577
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff83fe3ff8c3300f80c10fc8cfc00c00fcf3f3c3e
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1070729577
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370c13307cc103f30fc00c3030c0f00c1
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfff200fb03e0fcb3f2f334cf2f3c8ff2
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 1070737577
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03070c1c03400100c00fcc3f0c01
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfff200fb3f200cb0320fc8ff2
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 1070745577
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ef3370c133370fc00c00fc03043f2
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 1070777577
noncomputable def c2167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32d6739012acb59ce6b2a8000d250000965880400032d6711012a00264c4e438000201ac8e00008049590009cf4000000006000020009cac756400273d00000003201
noncomputable def c2167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x255c965ad55d572596b55abaa0d59d240022596b55001c965ad56aea812cb45012a0d59d2404a812cb45abaacb59ce4000012cb4503aa04b2d140ea8356749
noncomputable def c2167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63001421625) c2167tll c2167tlr
noncomputable def c2167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x80001638000013989221c80000e0a472000038275640000e08958800966575620025996aea812c9597564006ad540ea812c95900220025996aea8000969
noncomputable def c2167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116000120eb2e8000483755c965ab68957001aada755c006ab68002012cada001c965ab680ea81398ca75640026ac804a81398caabaa04e63289572596ada
noncomputable def c2167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 642366049958) c2167trl c2167trr
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 642366155605) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1a4b2c04b00048000), (unpackWindows 14 3 5 0x2aea81d5012aeac89593aae255c003ab239c8791c843900020000), c2167t⟩
theorem c2167tll_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tll.values = true := by
  decide +kernel
theorem c2167tlr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tlr.values = true := by
  decide +kernel
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63001421625) c2167tll c2167tlr (by decide +kernel) c2167tll_closed c2167tlr_closed
theorem c2167trl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167trl.values = true := by
  decide +kernel
theorem c2167trr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167trr.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 642366049958) c2167trl c2167trr (by decide +kernel) c2167trl_closed c2167trr_closed
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 642366155605) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 1070817577
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c1c304c0100c00fcc3f3c01
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfff200fb3f2f3f70320fc8ff2
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 3630881577
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c30403230cb00100c00fcc3f00c1
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe30cc03ecfc8ff2ffc8cfe
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 12590881577
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cccfe00cc00f00f83c10fc80fc00c00f003040fe
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 16430881577
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c30703230cbc0100c00fcc3f00c1
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30cc03ecfc8ff2ffc8cfe
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 25390881577
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff803e03f8cfe03043c100c03f003f03f2
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cc3f330fccff
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 2351361577
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04c3fc03ff0cffc003f0c0fc000c00ff0300f003fc
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ffe0c0cc30cf0ffc8003e00fc833f203fc803fe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 17711361577
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c83f200fbcfc03040fc00c03f033f03c1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc330ff8ffefff8c3f
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 18991361577
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83c10fc803e33f3cfc00c03f003f00c1
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 17711521577
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e03f0403f2000fbf0fc000c000fc3c3f000c1
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fff3fe00ff833fe3cff83033
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 18991521577
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83f200f80fef3f00c100c00fc33f03c1
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff8c33f0cfc3f
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 2351841577
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f200fc800c103ff0cffc03f04c0fc00ff0c03c000c00ff0003f0c3fc
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c3fcf0c33c03cf0cf3c0ffe0c0cc003e03fc83ff200ff80ff3
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 4911841577
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x136780f1caa949e03c72aad2780f1caa93d40002a7800245a748e000003c5a4acf50000a9e0000d38c806cf500078d40000000c80400200078a40000000060000045a718093d4001e350002000048e
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb49e001d51d3678007547226c78e64fed291e3993f4da478e64fe5278007547011278b6c7deaa8000383000078b4e0d36900f17e694a403c5f9ad2900f17e601120000e0e5291e3993f
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591364298678) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5b169c0038000), (unpackWindows 12 3 5 0x226c9b4ad294a524d9f693e527d9ea93d402240020000), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591364298678) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 17711841577
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c83f200fbcfc03040fc00c03f033f03c1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffc330fcfffe0ff8ffe30ccc3f
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 18991841577
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0ff83c10fc803e33f3cfc00c03f003f00c1
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fccc3ffff8c33f0cfc3f
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 2348801597
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04c3fc03ff0cffc003f0c0fc000c00ff0300f003fc
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f300ff80ffe0c0cc33f3
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 3628809597
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fc00ff3003c0ffc33ff0003f00ff0c3fc033f0000c30030ccfc0cff0
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30034c0cd33f043fc1cff04c0c103f0400c103ff30ffcc03070fc1
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff8303330ff80ffec3ffb003e00ff8cfcd03f370fcd000fb03fe
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcc33c33cfccf3f0ff333fccc3f300fcf03f303fcc30cf
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 3628825597
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a517e649489b0007545012517e649400045a3201000917e649492945f9925949278bf3600449e2fcd8249278bf36000200078a4000000006000001e2d1804d94001e3500000003201
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x249203c6cfe52480f1b3f926c03c5eac00000f1693226c03c5eac04480f1b3701120000e0c9291e2f4e694a478bd3993650000a9e000800012380021e2d48e012478bd39acaa8000383
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515508688197) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5e78b40038000), (unpackWindows 11 3 5 0x124d889b4a5224a402493654a49249202240020000), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515508688197) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 3628849597
noncomputable def c2185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc03ff00ff0003f00cfc00cc03330000c030300f0c03f30
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400cd303340ccd33034c30d033040fc130034cf0d
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2185tll c2185tlr
noncomputable def c2185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc0ffe0c0cc3c3300cf80f3e33f34003e030f803fe
noncomputable def c2185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30cf0f33c33cf0cfcc0ff30c3cc3cf300fcc3ff3
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2185t⟩
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tll.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlr.values = true := by
  decide +kernel
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trl.values = true := by
  decide +kernel
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trr.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 3628873597
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd30f34cf0d33034c30d3033400c103f0400fc000c00ff0033f0c00d
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf0fccc03f30f33c30330f0cc03fe000f80c3e03ff83333
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 3628889597
noncomputable def c2187tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc0c3f330fc003f0303ccc0f300fc0ffc30ff033fc33030000c0303003fc33ff0
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003f700fdc00f73fc1000f4c03d33f040fc1c3f0400c10fff33ffcc03043fc1
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c2187tll c2187tlr
noncomputable def c2187trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f30c0cc03f3c3ff8c3fe03ff8cffe00ff8cffd000f80ffdc0ff4c3fdc3ff703fe
noncomputable def c2187trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcf33f3c3fcf03f3c33cfccf3f0fcfc0f3f30cf00f3cc0cf0033f00cf0c33cc3cf
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c2187t⟩
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tll.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlr.values = true := by
  decide +kernel
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trl.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trr.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 3628905597
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89a00075c50008000123a8e700075c50001168c805ce700075c54d1c001d7168e580078cc4d16001e33000200078a4000000006000001e2d1807396001e3300000003201
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226803c5cbc04480f1a37739c03c5cbe8e700f172f4d1c03c5cbdcb98000383a2e60000e0d345800099e7396000267a8e5800099e01120000e0c00000f1693
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568513678) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 10 3 5 0x89a268ea39ce739345d1cb739602240020000), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568513678) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 3628929597
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff400c103f04c03d03fc03ff0000c030f00cfc000fc
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03f30c33c33cf00ff80ffe03ff4cffd000f83033
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 3628953597
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd33ff40fc1300f4c0fd00ff00ffc000c00ff0003f000c1
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f300ff80ffe0c0cc33f3
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 4909121597
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21880000c0800000032010001178c804c43000020100000000600000262f180000800262b1b230000201
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11604c64fc00001317935c9a000249c8b900096c693640000c08002000058e000898bd6380458000483
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2500207837954) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 10 3 5 0x24d911725c9a022db231886918843100020000), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2500207837954) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 4909281597
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11604c64fc00001317935c9a000249c8b900096c600080001638002262f58e0116000120db230000302318c0000c0a46300003020000000c8040000000180000098bc60000200098ac0001178c8064d90000302
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 9 3 5 0x49b222e4b934045b646918c63180020000), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 4909441597
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3040ffc33ff000fc000c0c0f003fc0c0fc
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff8c0fe00ff8003eccf040fc130008c03e
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2193tll c2193tlr
noncomputable def c2193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc33f3ccfcf303333ffb00330c0cc03f3
noncomputable def c2193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcffcf300f0c33c33cf
noncomputable def c2193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2193trl c2193trr
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193trl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trl.values = true := by
  decide +kernel
theorem c2193trr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trr.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2193trl c2193trr (by decide +kernel) c2193trl_closed c2193trr_closed
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 4909921597
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e03f04c002300fb300133ff03001303f0003003fc000fc03ff000c1
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 4910081597
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e0c00b3002300f80fc133ff000c1303f0003003fc000fc03ff0c002
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 4910241597
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffe00ff8c3fe300f8c002000f8c0fe003040ffc33ff000fc000c00ff0303f00fc1
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 4910721597
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff803fe30ff8c03e300c8003e303f800c133ff33001303f0003003fc000fc03ff00fc1
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 4910881597
noncomputable def c2198tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f04cffc00304c0fc000c00ff0003f00ffc
noncomputable def c2198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff8c0fe00ff8003ecc0c8f032fc0c8c03e
noncomputable def c2198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2198tll c2198tlr
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2198t⟩
theorem c2198tll_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tll.values = true := by
  decide +kernel
theorem c2198tlr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tlr.values = true := by
  decide +kernel
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2198tll c2198tlr (by decide +kernel) c2198tll_closed c2198tlr_closed
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 4911041597
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffe00ff8c3fe300f8c032000f8c0fe003040ffc33ff000fc000c00ff0303f00fc1
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cf0ffcf33f303fcc03f30c0cf30330cfcf3ff3
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 4911521597
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e03f04c032300f830c133ff000c1303f0003003fc000fc03ff330c1
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 4911681597
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff8c0fe00ff8003e0c3cb30f2300f80fc133ff000c1303f0003003fc000fc03ff0c032
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3ccfcc0ff300fcccffe0c0cf30330cfcf3ff3
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 4911841597
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff0c3fc03ff0c0fc000c00ff0003f003fc
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe30ff8c03e03f04c032000f8c0fe
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc33f3ccfcf30f30c0cf30330c3cc03f3
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcffcf300f0c33c33cf
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 15148801597
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304f3fc3fff000fc000c00ff03c0f0f0fc
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033000f803fe03ff803f3
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 16428809597
noncomputable def c2204tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c0fc30ff3c3fcf00f000fc000c3c03003fc0c0fc
noncomputable def c2204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd03f04f00d3c33400c133ff3cffc0fff0f0c1
noncomputable def c2204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2204tll c2204tlr
noncomputable def c2204trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f303ff83033cc0cfc03e0ff34ffcd000f803fe
noncomputable def c2204trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0c3fc33ff03ffc3ff30cfccf3f303fccfff3
noncomputable def c2204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2204trl c2204trr
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2204t⟩
theorem c2204tll_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tll.values = true := by
  decide +kernel
theorem c2204tlr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tlr.values = true := by
  decide +kernel
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2204tll c2204tlr (by decide +kernel) c2204tll_closed c2204tlr_closed
theorem c2204trl_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204trl.values = true := by
  decide +kernel
theorem c2204trr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204trr.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2204trl c2204trr (by decide +kernel) c2204trl_closed c2204trr_closed
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 2) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 16428849597
noncomputable def c2205tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03c3c0ccf03f3c000f0303c000c003f003fc00c3c
noncomputable def c2205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d3f034330d3cc34f00d003040fc10c0343c0d
noncomputable def c2205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c2205tll c2205tlr
noncomputable def c2205trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc03fe03ff830333ff34003e3c334fccd3cf340c3e
noncomputable def c2205trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff033fc3cff0cffc00ff0fccc00f300fcc30ff
noncomputable def c2205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c2205trl c2205trr
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2205t⟩
theorem c2205tll_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tll.values = true := by
  decide +kernel
theorem c2205tlr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tlr.values = true := by
  decide +kernel
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c2205tll c2205tlr (by decide +kernel) c2205tll_closed c2205tlr_closed
theorem c2205trl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205trl.values = true := by
  decide +kernel
theorem c2205trr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205trr.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c2205trl c2205trr (by decide +kernel) c2205trl_closed c2205trr_closed
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 16428865597
noncomputable def c2206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f040ffc0fff000c10c3f003fc000c00ff0003f033fc
noncomputable def c2206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e3ff34003e0c0f8f3cd0c334f0cd0cf343fcd
noncomputable def c2206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2206tll c2206tlr
noncomputable def c2206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0cc30f33c3cc0ffe03cf83f3e00ff83033
noncomputable def c2206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffcfff33cfcc0ff30ffcc30ff
noncomputable def c2206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2206trl c2206trr
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2206t⟩
theorem c2206tll_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tll.values = true := by
  decide +kernel
theorem c2206tlr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tlr.values = true := by
  decide +kernel
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2206tll c2206tlr (by decide +kernel) c2206tll_closed c2206tlr_closed
theorem c2206trl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trl.values = true := by
  decide +kernel
theorem c2206trr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trr.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2206trl c2206trr (by decide +kernel) c2206trl_closed c2206trr_closed
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 16428889597
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff7f0fd3cff7f03d03f04f03d3c3f7fffcfc3f3f3fcfc0f00030fc0c00ff0003f000c1
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3ff0c3fc303300fcc03feffff4003e03ff8f0ff
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 16428905597
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89a80075c50008000123aaf780075c50001168c805ef780075c54d5e001d716af580078cc4d56001e33000200078a4000000006000001e2d1807bd6001e3300000003201
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226a03c5ebc04480f1ab77bde03c5ebeaf780f17af4d5e03c5ebdeb98000383aae60000e0d355800099e7bd6000267aaf5800099e01120000e0c00000f1693
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568513678) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 10 3 5 0x89aa6afabdef7bd355d5eb7bd602240020000), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568513678) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 16428929597
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f433fd3c0f400c103f0430fd03ff003fc0cff000fc000c00ff00c3f03ffc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc0ffe0c0cc003e0fff4fffd00ff803f3
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 2) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 16428937597
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff430fd3c3f403fd003040fc1000c00ff0003f0f03d
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f30c3fc33ff00ff80ffe0fff4fffd000f83033
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 16428953597
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f03d3c3f400c1000c00ff0003f00fc1
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033000f803fe03ff803f3
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 17708961597
noncomputable def c2212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc00307f0fc0fff0fffc003f3c0fc000c3c03003fc0f0fc
noncomputable def c2212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe0cffbf03e3c3fbf0fe000fbc03efc3040fc1fc008f03e
noncomputable def c2212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2212tll c2212tlr
noncomputable def c2212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcf3033fc0cc03f33fffbfffefcff80ffe0fff83033
noncomputable def c2212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff0c3fcf0fffc3fff3ff
noncomputable def c2212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2212trl c2212trr
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2212t⟩
theorem c2212tll_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tll.values = true := by
  decide +kernel
theorem c2212tlr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tlr.values = true := by
  decide +kernel
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2212tll c2212tlr (by decide +kernel) c2212tll_closed c2212tlr_closed
theorem c2212trl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212trl.values = true := by
  decide +kernel
theorem c2212trr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212trr.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2212trl c2212trr (by decide +kernel) c2212trl_closed c2212trr_closed
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 17709121597
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21880000c0800000032010001178c804c43000020100000000600000262f180000800262b1b330000201
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11604c66fc00001317935cda000269c8b980096c69b660000c08002000058e000898bd6380458000483
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2637646791426) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 10 3 5 0x26d991735cda022db331886998843100020000), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2637646791426) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 17709281597
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11604c66fc00001317935cda000269c8b980096c600080001638002262f58e0116000120db330000302318c0000c0a66300003020000000c8040000000180000098bc60000200098ac0001178c8066d98000302
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 9 3 5 0x4db322e6b9b4045b666998c63180020000), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 17709761597
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfef0f80fe00f83c1f008c3ef3f00fc33f0c3c00c03f0f0f00c1
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc330fcfffe0ff8ffe30cfc3f
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 17710081597
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3ef00803ef0fbcfc03040fc00c03f033f03c1
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc330fcfffe0ff8ffe30ccc3f
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 17710241597
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef00803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 17710721597
noncomputable def c2218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3073001fc004f0fc000c00ff0003f3f0fc
noncomputable def c2218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fbf03e3c3f8003e300cbc032fc0c8f03e
noncomputable def c2218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2218tll c2218tlr
noncomputable def c2218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3033fc0ccfffe3cffbf3fe03ffbfffe
noncomputable def c2218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff3ff0ffff33ff0c3fff0ff0cffcf3ff
noncomputable def c2218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2218trl c2218trr
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2218t⟩
theorem c2218tll_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tll.values = true := by
  decide +kernel
theorem c2218tlr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tlr.values = true := by
  decide +kernel
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2218tll c2218tlr (by decide +kernel) c2218tll_closed c2218tlr_closed
theorem c2218trl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218trl.values = true := by
  decide +kernel
theorem c2218trr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218trr.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2218trl c2218trr (by decide +kernel) c2218trl_closed c2218trr_closed
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 17710881597
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 17711041597
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 17711361597
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2222M : Machine 4 := unpackMachine4 17711681597
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 17711841597
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 18988801597
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83c100f80fe33f3cfc00c03f003f00c1
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cc3f330fccff
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 1135369457
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303033c00fc
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0fb3cd03370cd0f37032
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 1135849457
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c133040fc00c303000f0c01
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03e30cf032c3343cdcf3403e
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 1133769577
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343fc030433c00c033000f00fc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e03083c200f8c33
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 1134249577
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c103340fc00c003c0cf03fc
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333ccc330f0803e0cf8333
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 2415377217
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c000100c303003c00c1
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c3300c803e00340cdc33703e
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 15215377217
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c000100c3c3003c00c1
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c333334032c0340cdc33403e
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 2415857217
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x343c1cf04fc103070c100c30300004cc1
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3303cf0f3c0f80fec33403200fb0fe
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 15215857217
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373c13f0400d03070c100c3c3000043c1
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3303cf0f300f80fec334ccd00cb0fe
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 1132849217
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf3303343cd00c0330030403e
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 1133017237
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c000c0c040cd
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 1133017257
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c000c00040cd
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 1133017277
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300080c200f80c100c000c0c040cd
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 1133017297
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030803e00cc0c100c000c0c040cd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 1133017337
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c000c0c040cd
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 1133017357
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c000c00040cd
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 1133017377
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300080c200f80c100c000c0c040cd
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 1133017397
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030803e00cc0c100c000c0c040cd
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1133017437
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303340c200f830100c0c3000f00c1
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1133017457
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c30803ec0080cdc3340c203073013c04c0100c003c0c070c1
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1133017477
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c303000f3301
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f80c203370cd300b0c2
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1133017497
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c003c0c040cd
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 1133017557
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c003c0c040cd
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1133017577
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c003c0c040cd
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 1133177217
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e030400d00c00010c040cd
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1133337217
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300c040cd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 2413497217
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0cd00c030103040c2
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 8813497217
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0cd00c030103040c2
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 15213497217
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0c100c0c300c040cd
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 1133817217
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3303080cd0f3430100c033003043c2
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 1134297217
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330f083cd03080c100c0301033403e
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 1134617237
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f80f203370cdc3cb0c13c040c10c04030c0c0c0ccc04cc1
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 1134617257
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0f200f803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 1134617277
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3c803ec0c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 1134617297
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03ec0cf0f2c3340f200f8cc103070c1cc0403030303013c040cd
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 1134617337
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303340f200f830100c000c30300c1
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 1134617457
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fb032c3040cdc3340f2
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 1134617477
noncomputable def c2261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ad9d69b8aaea01da6e010a80769b8aaeb675a6e2aba800058c00000000602ab38000180aece000060010a8000da4
noncomputable def c2261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806abada765cc042b69d9732abad9d65cc042b69da6e2aba80765cc042a01d973010ad9d65cc
noncomputable def c2261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c2261tlll c2261tllr
noncomputable def c2261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ada7672daaeb6759cb410ad9d672daaeb69d9cb6aba807672d5d56000ec761558003b1d8576000ec7410a807672d
noncomputable def c2261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x20eb3ad55755baceb558556eb3ad561558eceb550001675a1040005a768415d563b3ad540080eceb55
noncomputable def c2261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536910901) c2261tlrl c2261tlrr
noncomputable def c2261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1280017) c2261tll c2261tlr
noncomputable def c2261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755ced3b555d56eb4ed56155bad3b550020eb4ed561558ed3b5585573b3ad540084eceb555d563b4ed540080ed3b55
noncomputable def c2261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d563b3ab697558003ada8556000eb6a15d800038200213b4ed5410a807676d5d560000e08002000068e
noncomputable def c2261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776619861) c2261trll c2261trlr
noncomputable def c2261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21558ed3ada85573b3ab680084eceada5d563b4eb680083aceada00203b3ab69755baceada8556eb3ab69755ceceada
noncomputable def c2261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a000120c0084ed3ada00200026b89755ced3ada5d56eb4eb6a155bad3ada0020eb4eb6a155ced3ada
noncomputable def c2261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163030746) c2261trrl c2261trrr
noncomputable def c2261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709490394) c2261trl c2261trr
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed675803b4ed375a63b4e7673ace1d9c00240018000), (unpackWindows 8 3 5 0x85760856aba80108556baac0020000), c2261t⟩
theorem c2261tlll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlll.values = true := by
  decide +kernel
theorem c2261tllr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tllr.values = true := by
  decide +kernel
theorem c2261tll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c2261tlll c2261tllr (by decide +kernel) c2261tlll_closed c2261tllr_closed
theorem c2261tlrl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlrl.values = true := by
  decide +kernel
theorem c2261tlrr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlrr.values = true := by
  decide +kernel
theorem c2261tlr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536910901) c2261tlrl c2261tlrr (by decide +kernel) c2261tlrl_closed c2261tlrr_closed
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1280017) c2261tll c2261tlr (by decide +kernel) c2261tll_closed c2261tlr_closed
theorem c2261trll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trll.values = true := by
  decide +kernel
theorem c2261trlr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trlr.values = true := by
  decide +kernel
theorem c2261trl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776619861) c2261trll c2261trlr (by decide +kernel) c2261trll_closed c2261trlr_closed
theorem c2261trrl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trrl.values = true := by
  decide +kernel
theorem c2261trrr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trrr.values = true := by
  decide +kernel
theorem c2261trr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163030746) c2261trrl c2261trrr (by decide +kernel) c2261trrl_closed c2261trrr_closed
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709490394) c2261trl c2261trr (by decide +kernel) c2261trl_closed c2261trr_closed
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581832021) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 1134777217
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f0103070c1300430100c0001c007301
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303cb0f200f803230340cdc337032
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 1134937217
noncomputable def c2263tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x541ce735029b0739cd54d6b9ce7350014e739cd40a6b9ce7356b5ae739cd400039ce529000107394a400000f05110000000060000000032010008001e0940001e0e529
noncomputable def c2263tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x535a001e135ad6800784d535a03c1cd5ad680f0735029a001e135ad69e0e735001403c1cd40a69e0e7356b5b0739cd40051e0e735535a7839cd40a680f0735
noncomputable def c2263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432037943093) c2263tll c2263tlr
noncomputable def c2263trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x51e0e6ba029a7839ae94d6c1ce6ba00150739ae80a6c1ce6ba6b5b0739ae80a6b9ce6ba535ae739ae9ad6800099e029a00026794d6800099e0014e739ae9ad6b9ce6ba
noncomputable def c2263trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53660000e0dad98000383535a001db09ad680076c201120000e0dad680f06ba0014001db080a680f06ba6b5a7839ae800500f06ba535a03c1ae80a680076c2
noncomputable def c2263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432000456378) c2263trl c2263trr
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x781e0e839ce7380038000), (unpackWindows 6 3 5 0x1ad6a9ad029a00280020000), c2263t⟩
theorem c2263tll_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tll.values = true := by
  decide +kernel
theorem c2263tlr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tlr.values = true := by
  decide +kernel
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432037943093) c2263tll c2263tlr (by decide +kernel) c2263tll_closed c2263tlr_closed
theorem c2263trl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263trl.values = true := by
  decide +kernel
theorem c2263trr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263trr.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432000456378) c2263trl c2263trr (by decide +kernel) c2263trl_closed c2263trr_closed
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 2415097217
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30cf0f2c3340f200f8cc103070c1cc04030c0c03013c040cd
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 2415577217
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1cc04f0100c30300c040c1
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c3c803e03370cd03cb03e
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2413025217
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c3c00c100c303003c30c1
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c333c0803ec334302cc0b03e
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 3693025217
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30ccf020008302cc0803e
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 4973025217
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c13f040c100c00f0c3c30c1
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30ccf02c008302cc0803e
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 16493025217
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc103343c1cf04fc1f0040c100c00f0c3c30c1
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c333c0bf02c008302cc0803e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 17773025217
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c3040f000c3030c3c0cc1
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fc0f80fec3f8f02fc08302c337c02cc0803e
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 1133185217
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c3303340300304302
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 1133345217
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03340300304302
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 2413505217
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3373c13f040cdc304cc100c303003043c1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3303cf0f3c0f80fecc08f0200fb0fe
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 1133825217
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf330f3430200c00c1033403e
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 1134305217
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff300ccc333ccc30200f80cd00c00c10f3433e
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 1134785217
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33fccb3323cc803ec337cc103370c100c00c13304332
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 3695425217
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804044d60bab87313582eae00449e0bab8000000006000001e0b1800001582c601cc49e0bab8
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b98001e1348974175641625d05d590489700076410008001e09400241758254b9905d60958970007641
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68563457) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x225cbac16c889700f05b2625c03c16c80002eb05920008782d238002560b48e000003c16492e6000099e
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7312bac1cbdcc480f072f0112bac1cbdcc980003834b98782d3592e6560b4d601120000e0c04480f072f
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689850152370) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x105d575800f0ac16782c0038000), (unpackWindows 7 3 5 0xc4b889725cc731202240020000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68563457) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689850152370) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 4975425217
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803320033403cd03f343ff0003040cf0000c030f00cfc003c1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c0cfe0c0cc300f33fc8003e303c8ccf230fc800fe
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 15215425217
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcd0cf340fcd0c33403c10033403cd3ffc0fcf03cfc0f0f0000c0f030033c000c1
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0ffcc3cf30cfcc303f0c0cc00fe033f8033e03cc8003e03cf830f3
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 19055425217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8f3efcf803eff343320cf83cd3337ccd0f0403003c00c10334fcd
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fcccc33f0ccf3333ccc3f
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 1135585217
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf330f3433200c00c1033403e
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 15215905217
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33203f343fcd00f3400cd0c33433cd00304f3f03ffc0f0f0000c0f0303f3c003c1
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0ffcc3cf30cfcc303f0c3cc0cfe0c0cc0f3e000f8033e003f80cf3
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 1132873217
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc330cccf330f3403e00c00c1033433e
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 1135449277
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c83fdcff403e03f40c1c304c0c00c0cf033330fd
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 1135929277
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cccf300fb3fdc0cb03ec3f70c103f4ccc00c0c0c03043fd
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 1135449457
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304cfcf3f3c01f3c0c3c00c3c3033c3c3c
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff703200f83fd03f4cfdf3f4ffd
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 1135929457
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c010307c3df0f0cfc00c3c3030f3cfc
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300f8c3333cfffdf3f43fd3ff7032
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 3692889537
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff333fc03ff0c3fc303f330fc0cff3303c0ffc0303c0cfc00030cc0c003f003fc000fc
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c30cf0cf3c0ffe000f803fe0c0cc0ffd303f4c3fd300f73ffc003040fc1003f4cffd
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 4972889537
noncomputable def c2289tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cd726699d4000899a67508b726699d45b9a0bcf2e1ae6cd33cb801160bcf2e1ae682f3cb8011734cf2e16ea8000b9c6baa0002e7000002f3890000000006000004d33890012a0002e716e6cd33cb8
noncomputable def c2289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x99c48040005e712016baa0bcd39004a82f34e45baa0bcd39000000032015bab34cd391cd700179d4012b34cd39000200179d422dd79a6751cd75e699d422dc005e751aeacd334e4
noncomputable def c2289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 635869652) c2289tll c2289tlr
noncomputable def c2289trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x735c0bcda980024d335c6735d34cda98002000058e22dd34cda988b702f36a622dd79e6ad48b72679ab5735c99e6ad48b70007ab5000899e6ab40025e79aad735c001ead5cd75e79ab5
noncomputable def c2289trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b9a005dd3dae6801774f6b9b79a5d3c045de6974f5b9b79a5d3c045801774f5b9a99a5d3dae68000383011699a5d3c045800038322dc0001b79cd700006de5b9a0000e0dae6a66974f
noncomputable def c2289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 539964870) c2289trl c2289trr
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536902317) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb82f39a6779a53348000), (unpackWindows 7 3 5 0xe6b88b735cd5b9a022c0020000), c2289t⟩
theorem c2289tll_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tll.values = true := by
  decide +kernel
theorem c2289tlr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tlr.values = true := by
  decide +kernel
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 635869652) c2289tll c2289tlr (by decide +kernel) c2289tll_closed c2289tlr_closed
theorem c2289trl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289trl.values = true := by
  decide +kernel
theorem c2289trr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289trr.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 539964870) c2289trl c2289trr (by decide +kernel) c2289trl_closed c2289trr_closed
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536902317) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 16492889537
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff3f0fc0cff3f3fc003f0303cfc0f003f0000c3f03003fc0f0fc
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff0c0cc03fe03ff830ff3fff4f0fd3cff4f03d003040fc1003f4003e
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 17772889537
noncomputable def c2291tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x896e6799ac6adb99e66b0896de399ac000978e669000266799a46adb78e66b004a8000b9c4b6a0002e7000047337900000000060000002f179000013ccde416da8000b9c
noncomputable def c2291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3201000178bc80489680178d45b573ccf2d000200178d46ada005e3516d5c733cb401133ccf2d0044c733cb44b560bc72d16d582f1cb44b571ccf2d12d5cf33cb4
noncomputable def c2291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18390916276) c2291tll c2291tlr
noncomputable def c2291trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x896c7335e66adb1ccd79889682f15e6225a0001779ab680005de6ada0bc579800202f14be00091ccd2f9ab68007aad0008001ea948968007aad000800012380024f334be
noncomputable def c2291trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12d5e6796cf5b5799e5b3d6d5de396cf011378e5b3d2d5de396cf011399e5b3c04480176c74b56005db1d2d580003836adb3ccd79804480003835b560000e0d6d580176c7
noncomputable def c2291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590238397926) c2291trl c2291trr
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107409921) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e6f1c80179e671ccc1788000), (unpackWindows 7 3 5 0xd5b4896adab4b5602240020000), c2291t⟩
theorem c2291tll_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tll.values = true := by
  decide +kernel
theorem c2291tlr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tlr.values = true := by
  decide +kernel
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18390916276) c2291tll c2291tlr (by decide +kernel) c2291tll_closed c2291tlr_closed
theorem c2291trl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trl.values = true := by
  decide +kernel
theorem c2291trr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trr.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590238397926) c2291trl c2291trr (by decide +kernel) c2291trl_closed c2291trr_closed
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107409921) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 1135457217
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8ffdf3f43fdfff40fd30f7c3df00403033c3cf00304cfd
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 1135937217
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cf0323ff7ffd00fbcfd03f4cfd30f4030f0040c1f0f43fd
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 3692929217
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f400c103f04c03d0cfc00ff0000c030f000fc03ff0
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30330c33c33cf000f803fe30ff40ffd33ff40ffe
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 4972929217
noncomputable def c2295tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1deb2010112f9be6c12c4be6f9b00000000c80404480ef9b00000000060000000ef5900000f9bd6412c480ef9b0
noncomputable def c2295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2258001df148964df37a5625937cde958961df37a50008001de940021df37a5225877cde940024df37a5
noncomputable def c2295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81703425) c2295tll c2295tlr
noncomputable def c2295trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2258f9bd33889600ef4ce625803bd33800200ef4ae00080001238896000089e625800022780023e6f4ae
noncomputable def c2295trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b1337cd8fd2c49df363f011337cd8fd2c4800763f01120000e0d2c880003830112001d8fc0449df363f
noncomputable def c2295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689598227662) c2295trl c2295trr
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689532790725) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f99df37cde03bc0038000), (unpackWindows 6 3 5 0x1896112c4b1202240020000), c2295t⟩
theorem c2295tll_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tll.values = true := by
  decide +kernel
theorem c2295tlr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tlr.values = true := by
  decide +kernel
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81703425) c2295tll c2295tlr (by decide +kernel) c2295tll_closed c2295tlr_closed
theorem c2295trl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295trl.values = true := by
  decide +kernel
theorem c2295trr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295trr.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689598227662) c2295trl c2295trr (by decide +kernel) c2295trl_closed c2295trr_closed
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689532790725) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 6252929217
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fb3fd00fb0fd3f040fd0ff43c1c304cc13fc00300fc33f003073c1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003f03330cf3fec3f83fe00cf00f
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8812929257
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e00ff83033003040fc1000c003f000c3000fd
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8812929457
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb46d36ba290048adab6d8000936ba29091b2dae8a4b46cb6ba29091b4dae8a4b46c03ba29000200ee8a4246c03ba2900004dab690000000006000002dab690000003cda400022dae8a4
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2368b56db39012279b6ce63688007b390008001e6940488007b390122d5b6ce400000032010000d5b480404880f36d8012336adb62368cdab6d88da203cdb600001e6d201
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433281079000) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x246cb6ad2dad1b2dab4b6b46c0002a78002000048e246c0002a780022dab4b6246c001e75491b1e6d5c5b46c79b5716d1b356d5c50008d5b571491b356d5c5000879b5716d1b00079d5
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44800774f8d92001dd3c0449e6d72f0112d5b5cbe364b56d72f8d9279b5cbed1b00f34b601120000e0c00200f34b6246d36ad2dad1b4dab4b6246c03cd2da36a8000383
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 618312886) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433265097529) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ccf36b56d9b56b6ac0038000), (unpackWindows 6 3 5 0x2d1b12368da202440020000), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433281079000) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 618312886) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433265097529) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 15212929577
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff0f03c000c3f03000fc3f03c
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f8003e0c3f8f0fd003040fc1003f7f0fd
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff83ffe3fffbf3fe00ff833fe3cff80ffe
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 16492929237
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0700c1cc33000c130304c3f03003003f0000c30030c0fc030cc
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcc3fe00ffb03fe0c0cf00fd000f8f03d0ff073fc1003f7003e
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 16492929257
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f400fd03f043fcc00304c03d0c3300ff00ffc003f0000c030f00cfc033cc
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff0c0cc03fe03ff830ff3fff40ffd33ff4c3fd3c3f403fd3cff4003e
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 16492929277
noncomputable def c2302tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11603d5b8178880f56e05e22005f132388b6a9c4c0116005f1323888017c4c0116daa71317889ea9c4c8e227aa713000055b57900000000060000000f579001167aa7131788b6a9c4c
noncomputable def c2302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b980f54b5c46603d52d40021eadaadc4660002e740020007aad0008dab6ab40001eaf2010000dabc806388d5b56e0011756d5b81788d5b56e00000000c8048b98000b9d
noncomputable def c2302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441824130784) c2302tll c2302tlr
noncomputable def c2302trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x803d56f800255b55be22f156d62988bc00f58a6c47003d629b11c55b58a6c470dab6b1711c1eadac522f0dab6b1711c0007ac5c46756d52d48bc0007ac522f07ab6b14002000058e
noncomputable def c2302trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1788b6ad9d78e22dab675e3889ead9d701167ab675d7889ead9d70116dab675c04580079d75e22001e75d7888000383c470000237804580003838e220000e0e38880079d7
noncomputable def c2302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600221681886) c2302trl c2302trr
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599640462517) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80f56d5a7ab40038000), (unpackWindows 7 3 5 0x188e08bc47115e22022c0020000), c2302t⟩
theorem c2302tll_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tll.values = true := by
  decide +kernel
theorem c2302tlr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tlr.values = true := by
  decide +kernel
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441824130784) c2302tll c2302tlr (by decide +kernel) c2302tll_closed c2302tlr_closed
theorem c2302trl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302trl.values = true := by
  decide +kernel
theorem c2302trr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302trr.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600221681886) c2302trl c2302trr (by decide +kernel) c2302trl_closed c2302trr_closed
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599640462517) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 16492929337
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f400c103f04f03d00c3030cc000c00c3000fc03ccc
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc3c330cccc30ff030f803fe003f40cfd000f83033
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 16492929377
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd3cff400fd03f04f03d3c3f433cc0ff300ff0000c003f00c33000c1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc3ff30c3cc33f30c3fc03fe03ff8033e3fff4003e03cf83033
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 16492929397
noncomputable def c2305tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2f57f5ec2ecb80f57b0012f57f5ec000075fd7900000000060000000f5790000157f5e4004b80f57b0
noncomputable def c2305tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8040458019d4cbb220067530045bfa9d4cbb2fd7f5ec00459ea9d4cbb227aa7532ec8bfa9d4c
noncomputable def c2305tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20390598576) c2305tlll c2305tllr
noncomputable def c2305tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x646757f52f591980f54bd22e757f52f40020007aad0000febc8048b98000c9d646600032748b980f54bd
noncomputable def c2305tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d8febfb759761eafedd0008febfb740021eafedd6467d7f52f49760007ac565d8001eb149761eafedd
noncomputable def c2305tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599674311869) c2305tlrl c2305tlrr
noncomputable def c2305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32174593) c2305tll c2305tlr
noncomputable def c2305trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d803d629aecb80196690008000163aecbbfa9669012e7aa59a6ecb9ea9669012efea59a404b8019669
noncomputable def c2305trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d8000239800255fd5be0009d7f56f997675fd8a625d957f629997655fd8a625d9d7f629800200f55be
noncomputable def c2305trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749663307942) c2305trll c2305trlr
noncomputable def c2305trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d9d4eaf1c976553abc765d954eaf1c002753abaf01160000e0eec88000383000954eaebc002033abaf
noncomputable def c2305trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb22febe7deec89eaf9f70116febe7deec880079d725d80ceaf1d976033abc70116001e75c0459eaf9f7
noncomputable def c2305trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749785226183) c2305trrl c2305trrr
noncomputable def c2305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662304486) c2305trl c2305trr
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749729083101) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3afed5fd003203d5fd79eaf7f527aa40038000), (unpackWindows 8 3 5 0xbb2e025eec8b2ec25d8022c0020000), c2305t⟩
theorem c2305tlll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlll.values = true := by
  decide +kernel
theorem c2305tllr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tllr.values = true := by
  decide +kernel
theorem c2305tll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20390598576) c2305tlll c2305tllr (by decide +kernel) c2305tlll_closed c2305tllr_closed
theorem c2305tlrl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlrl.values = true := by
  decide +kernel
theorem c2305tlrr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlrr.values = true := by
  decide +kernel
theorem c2305tlr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599674311869) c2305tlrl c2305tlrr (by decide +kernel) c2305tlrl_closed c2305tlrr_closed
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32174593) c2305tll c2305tlr (by decide +kernel) c2305tll_closed c2305tlr_closed
theorem c2305trll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trll.values = true := by
  decide +kernel
theorem c2305trlr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trlr.values = true := by
  decide +kernel
theorem c2305trl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749663307942) c2305trll c2305trlr (by decide +kernel) c2305trll_closed c2305trlr_closed
theorem c2305trrl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trrl.values = true := by
  decide +kernel
theorem c2305trrr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trrr.values = true := by
  decide +kernel
theorem c2305trr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749785226183) c2305trrl c2305trrr (by decide +kernel) c2305trrl_closed c2305trrr_closed
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662304486) c2305trl c2305trr (by decide +kernel) c2305trl_closed c2305trr_closed
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749729083101) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 16492929437
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0f0fcfc3f033fc3c0f3f03c000c3f03000fc030fc
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003e00ff83033003f4f0fd003040fc13c0f7f0fd
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 16492929457
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc00fd000f803fe003040fc1000c003f00c3f0f03d
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 16492929537
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc13c0f40ffc0fff000c10c3f003fc000c003f003fc033fc
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 16492929557
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f400c103f04f03d0c3f033fc000c003f003fc03ffc
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3cff40ffd3fff40ffe
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 16492929577
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc00fd000f803fe003040fc1000c003f00c3f0f03d
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 16492929597
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd3c3f4f03d003040fc1003f433fc03ff030fc000c003f000ff03ffc
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc03fe03ff8fffd3cff43ffd000f83033
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 17772929237
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc133f0700c1ccf3000c103f07000c3033303f0000c003f030fc033cc
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fc3033c0ff8c3fefc0cc003e3c0fb00fdcff0400fd3c3f403fe
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 17772929257
noncomputable def c2313tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44bd6f5d84c52f5bd761314bd73b44011203bd76131480ef5d8011203ced1131480f3b440000000060000000f36900000f5cda40044bd73b44
noncomputable def c2313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89b00077cd8a6c001df340022deb9a52262b7ae696298adeb9a5000877ae6948989deb9a5000079b48040002e6d2010008001e6962989deb9a5
noncomputable def c2313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2313tll c2313tlr
noncomputable def c2313trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229880ef4ae2262f5bd2b88988000a9e8a620002a7889880ef4ae2262001e75629880079d58a6c77adf3489b2deb7cd8a6cb7adf34002000048e
noncomputable def c2313trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112b7ae33d314adeb8bf0112001e33c0449deb8cf4c6a0000e0d31480078bf000803cd2d80023d734b601120000e0d3149deb8bf
noncomputable def c2313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377463035054) c2313trl c2313trr
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591394682829) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7ae603cdeb780ef5bd677ac0038000), (unpackWindows 6 3 5 0x229891314c5202240020000), c2313t⟩
theorem c2313tll_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tll.values = true := by
  decide +kernel
theorem c2313tlr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tlr.values = true := by
  decide +kernel
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2313tll c2313tlr (by decide +kernel) c2313tll_closed c2313tlr_closed
theorem c2313trl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313trl.values = true := by
  decide +kernel
theorem c2313trr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313trr.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377463035054) c2313trl c2313trr (by decide +kernel) c2313trl_closed c2313trr_closed
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591394682829) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 17772929297
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ccc0f30c3cc0cf30c3f0000c003f0c0fc003cc
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f73fc1003f4cfc1c03040fc1c3f043fc1
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff8f03e00ff8303ecc3f4f0fd000fb303e
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcc0ff0c3fc00ff0c0ccf033fc0cf00ff
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2315M : Machine 4 := unpackMachine4 17772929337
noncomputable def c2315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4480f3b3c4beb3b42cf2afaced0b3cabeb0b42cf0044c2d0b3c4beb0b42cf0044ced0b3c000879da09000059736900009685a0900004ed06900000000060000042d0690000003cda400022e76824
noncomputable def c2315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x225e79da151f579e76854225f685a1512fad973b3cabeb65cecf1f57da16854abeb35cecf0044cd73b3c4beb35cecf12fac173b3cabea03cecf0044c173b3cabeb05cecf0044d973b3c
noncomputable def c2315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304194661180) c2315tlll c2315tllr
noncomputable def c2315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x225e79ae755f579e6b9d5225f682e75489780079d57d5e001e755f57da0b9d500090b2e6940002e6d2010008001e6940005a0d2017d5eb9da1500000003201000079b48040024ecb9a5
noncomputable def c2315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x225e03ceab9f5780f3aae225f3b42ab8897c2d0aae7d5f0b42ab9f57ced0aae225e0002a79f57cecb9d500080001239f57c2cb9d57d5eb9ae754897c2cb9d5225f3b2e755f578000a9e
noncomputable def c2315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590472460757) c2315tlrl c2315tlrr
noncomputable def c2315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590472505428) c2315tll c2315tlr
noncomputable def c2315trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93b412d800200f34b67d5eb9daab9f579e76aae225eb9daab800242d04b67d5f685aab9f57d973aae225f685aab9f57cd73aae7d5f05ceab8897cd73aae225f65ceab88979e76aae
noncomputable def c2315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4beab9d970eafaae765c3abea79d970c0449e765c34bea79d970c044ae765c34beb685970eafa80003830113685970c0448000383000935cd2d800259734b64bea0000e0eafada165c3
noncomputable def c2315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 605500598) c2315trll c2315trlr
noncomputable def c2315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4beb0b2df3eafac2cb7cfabeab9adf3c044ae6b7cf4beab9adf3c044c2cb7cf4bea79adf3eafada0b7cf011279adf3c044da0b7cf4bea001df3eafa80077cf4beb682df3eafa9e6b7cf
noncomputable def c2315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4beb65cd76eafad9735db4beb35cd76d2fac1735dbabeb05cd76eafacd735db4bea03cd76d2faced05dbabeb3b4176d2fac2d05db4beb3b2df3eafacecb7cfabeb0b4176eafa80f35db
noncomputable def c2315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18470451151) c2315trrl c2315trrr
noncomputable def c2315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387859407) c2315trl c2315trr
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590492416686) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x5cec79dad0b59739ae705cc079ced085a13b2e165ae6b3cd7682c0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c2315t⟩
theorem c2315tlll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlll.values = true := by
  decide +kernel
theorem c2315tllr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tllr.values = true := by
  decide +kernel
theorem c2315tll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304194661180) c2315tlll c2315tllr (by decide +kernel) c2315tlll_closed c2315tllr_closed
theorem c2315tlrl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlrl.values = true := by
  decide +kernel
theorem c2315tlrr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlrr.values = true := by
  decide +kernel
theorem c2315tlr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590472460757) c2315tlrl c2315tlrr (by decide +kernel) c2315tlrl_closed c2315tlrr_closed
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590472505428) c2315tll c2315tlr (by decide +kernel) c2315tll_closed c2315tlr_closed
theorem c2315trll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trll.values = true := by
  decide +kernel
theorem c2315trlr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trlr.values = true := by
  decide +kernel
theorem c2315trl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 605500598) c2315trll c2315trlr (by decide +kernel) c2315trll_closed c2315trlr_closed
theorem c2315trrl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trrl.values = true := by
  decide +kernel
theorem c2315trrr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trrr.values = true := by
  decide +kernel
theorem c2315trr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18470451151) c2315trrl c2315trrr (by decide +kernel) c2315trrl_closed c2315trrr_closed
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387859407) c2315trl c2315trr (by decide +kernel) c2315trl_closed c2315trr_closed
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590492416686) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 17772929377
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e2d2010008001e29400000032014beb15c6cf2afac571b3c000078b48052fa80f1b3cabea03c6cf000045716900000000060000000f1690011203c6cf0044c571b3c
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22e369a6225e03c6ab9f578000a9e000800012388978000a9e000878da699f57ae2b8cd225e001e3540022e2b8cd225e78ae335f579e2b8cd225eb8ae335f5780078d5
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568506573) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4480077c74bea001df1d2fa80003837d5eb8da7580448000383abea0000e0c8979e369d67d5e78da75800200f14b6225f15c6ab9f57c571aae000915c52d8897ae369d6
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4be715c576eaf9c5715db4be603c576eaf980f15db012715c576d2faae2b7c7abeab8adf1eafa9e2b7c7011278adf1d2fa9e2b7c70112b8adf1c04980f15db
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953461135303) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792871086) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b880f15c5678ac0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568506573) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953461135303) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792871086) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 17772929437
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30433fc3cff3f3fcfc0f0f0fc000c3f03000fc3f0fc
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff83033fc0cc003e003f4f0fdfc3f4f03e
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 17772929457
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0330c3fc03fe000f8f03e0c0cc0fc1003f433fc000c003f000304f0fd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 17772929497
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f4f3fc000c003f00cff3f3fc
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fc03fe000f8f03efc0f83033
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 17772929537
noncomputable def c2320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1133ccf2d12d5cf33cb46adb99e66b08969eb99ac6ada7ae66b000266799a400087ae66900005733790000000006000004f33790000003d5e40896e6799ac
noncomputable def c2320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20007aa52262001eb740000003201000199bc8040001eaf201011203d73112d580f5cc401135ccf2d12d5d733cb45b575ccf2d16d580f5cc4
noncomputable def c2320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569222507700) c2320tll c2320tlr
noncomputable def c2320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x225a03d5799ab680f55e66adb3ccd798896d7335e66adb5ccd79800257334be000803d52f9ab88000b9e000800012388988000b9e00093ccd2f8896cf335e6
noncomputable def c2320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12d580078d75b56001e35d2d59eb96cf5b567ae5b3c04480078d74b5799e5b3d6d5e6796cf4c6e0000e0d71b8000383011399e5b3c0449eb96cf
noncomputable def c2320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829635) c2320trl c2320trr
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1836232768221) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7ae733c80f5ae673ccc0038000), (unpackWindows 9 3 5 0x35712262d5b4896adab4b5602240020000), c2320t⟩
theorem c2320tll_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tll.values = true := by
  decide +kernel
theorem c2320tlr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tlr.values = true := by
  decide +kernel
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569222507700) c2320tll c2320tlr (by decide +kernel) c2320tll_closed c2320tlr_closed
theorem c2320trl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trl.values = true := by
  decide +kernel
theorem c2320trr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trr.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829635) c2320trl c2320trr (by decide +kernel) c2320trl_closed c2320trr_closed
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1836232768221) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 17772929557
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc804044c6b1abc4bd71ac6af16f5c6b1abc011203c6af12f580f1abc0000000060000000f169000011ac5a416f580f1abc
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ade001e334897d6358ad7adf58d62b489780078cd000958d62948979e358ad000158b480400200078a5000878d6295eb79e358ad
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31642113) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4be60000e0c897c6b15d67adf1ac5758044800038300091ac52d889780f15d6225e0002679eb7800099e000803c52d9eb780f15d6
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f5d6357c75bd678d5f1c044d6357c74bd758d5f1c0449e357c70112001df1d2f580077c75bd6001df1d2f59e357c7
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578803135363) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 7 3 5 0xf5bc897adeb4bd602240020000), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31642113) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578803135363) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 17772929597
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0fbf0fd003f4f0fd000fbf3fc0030433fc000c003f03cff00fc1
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffc3fc0fff0fffff0330c3fff3fe0cff8f3fe0c0ccf0ff
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 19052929377
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb8b48040000003201000078b48052fa80f9b3cabeb95c6cf004480f9b3cabea03e6cf0044e571b3c4beb15c6cf2afac571b3c000195c5a400000000180000003c5a400004571690011315c6cf12fae571b3c
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x897ae36dd6000915c52d800265714b600087cda698002000048e0008b8da69800200f14b6225e7cae3b4897ae2b8ed7d5eb8ae3b48978007cd50008b8ae3340021f2b8cd7d5e001f355f579f2b8ed
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901797) c2323tll c2323tlr
noncomputable def c2323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44ae2b7c77d5e03e6abc04480077c77d5f95c6abdf57c571aaf225f95c6abc89780f9aaf7d5e0002a7eafa8000383225e0002a7c0448000383225e7cdb759f579f36dd64bea0000e0c897c571aaf
noncomputable def c2323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2afa80077e7abf603e576d2fa80077e7012603e576d2fde5715dbabf795c576d2fd80f95dbabf715c576c049c5715db4bf715c576d2fa9f2b7c7abeab8adf1c0449f2b7c7abea7cadf1c049e5715db
noncomputable def c2323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304242075591) c2323trl c2323trr
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153840340438) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1f395c62b880f13e56b8ac0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901797) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323trl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323trl.values = true := by
  decide +kernel
theorem c2323trr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323trr.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304242075591) c2323trl c2323trr (by decide +kernel) c2323trl_closed c2323trr_closed
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153840340438) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 19052929577
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe03ffbf0fd003f4f0fd000fbf3fc0030433fc000c003f03cff00fc1
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff3c3fff0ff0cffcf03ffc0fc30333fffbfffefc0cc30ff
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 2412937217
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03ec3f403e03f8fc10f073c1c304030c0c00c133040fd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 3693097217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb0fd00080fe3f043c1cf040c100c3001c3040fd
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 3694697217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 4973097217
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb00200fb0fe03f73c13f070c100c00c10f070fd
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 4974697217
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb0fdc0c80fe3f043c1cf040c100c0c30c3040fd
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 16493097217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cc03ec3f700203fbfc1cf04fc1c304030f0040c10f040fd
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 16494697217
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 17773097217
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1f3043c1cf070c100c30300304cc1
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e03f70fdf00b03e
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 17774697217
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e0ff4ffdfff40fd33f40c100c3c300f07cfd
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc3fe03fbcfefff8c3f
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 1133105237
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c200f80c100c000c03300fd
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 1133105257
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300080c20f080c100f40cc00c000c00040fd
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 1133105277
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330f0803e030403003300fd
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 1133105337
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330ff40c103f40cc00c03300f303c2
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 1133105357
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300080c20f0830103040cc00c000c00040fd
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 1133105397
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330f080fd0ff43cc00c00cc030403e
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 2413425217
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03e3f0803e03f83c203f70fdc304030c0c00c133073c2
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 8813585217
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f83fd0f080c100c033003f433e
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 1133905217
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc3fd0f080c100c033003f403e
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 1134385217
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc3333ccc3c200f80fd00c00c10ff433e
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 1134705237
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c333fc83f2cfcbff203f40c1c304ccc00c300cf3330fd
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 1134705257
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff200f83f200c8cf2f3cb3f2
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 1134705277
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ec3f70c103f7ccc00c0ccc03043f2
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 1134705337
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330ff40c103f4ccc00c030c3f303f2
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 2415025217
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3040fdc3f70c100c30300304cc1
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe30cf03e3fcbff200f8cfe
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 6255505217
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000048e000878ad239ccc00078cd011315df0e5384c577c394b98001f14400000032010001158c8048971e2bbb0000000006000001e2b180c25c78aeec000200078a5
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x225c001d91f09700076474b98000287c04480f172f4e1203c5cbc044800038366260000e0f09c1e2b4de7330000267889c1e2b4de4b9803c5789cca0000383
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988562) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278ac0038000), (unpackWindows 10 3 5 0x1ccc6138227184b889725cc4e1202240020000), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988562) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 16495505217
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff70320ff40fdf3f4ffd0f07c010307cf000c0cf00fc3c3d
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe00f80fef3f8c33
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 19055505217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbcfd0fc803e0f040fd00c03f00304cfd
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 3692953217
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffd000f803fd30ff40ffd300f400fd000c000c103f04c0fd
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ff30c33c33cf00fcc33f303ff830330c3cc0ff3
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 4972953217
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9161df37c52458001df1591600077c5000877cdf140004deb201000000006000000003201000077ac80400200077a5
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8f9be2b9916000089e000803be2b8002000048e000937cdf149164df37c5645937cdf14916000089e
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723923904453) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12203be6cc00000ef5930000f9bd64c0448000383645803be3389163e6f8ce6458f9be33a2c88000383
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b2337cd8fe2c89df363f012337cd8fe2c8800763f0122f9be6ce2c8be6f9b30122001d8fc0489df363f
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390284499379) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624381851854) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f99df37cde03bc0038000), (unpackWindows 6 3 5 0x22c88091645848b00020000), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723923904453) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390284499379) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624381851854) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 8812953257
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03fe0c0cc03f303f0400fd000c0030c00304003e
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8812953457
noncomputable def c2355tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x79b480400200079a50000000c80491b4dae8d4b46d36ba350000356d201b46cb6ba3500022dae8d4246cb6ba35091b00ee8d40000000060000200ee8d4b46c03ba3500024dae8d4
noncomputable def c2355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x91b00079d5b46c001e75491b1e6d5c5b46cd5b57140021e6d5c5b46c79b57163689e6db390008d5b5716368b56db398da2001ece4048b56db39012279b6ce491b356d5c5
noncomputable def c2355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461602105) c2355tll c2355tlr
noncomputable def c2355trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8daa0000e0c0002dab693b46c03cead800200f3ab6246c03cead80448000383246d36aeadad1b2dabab6000936aead80022dabab6246c0002a7ad1b0000a9e246cb6aeadad1b4dabab6
noncomputable def c2355trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4880f36db8da203cdb6c048cdab6db0122b6adb6e368adab6db8da336adb6e36a9e6d72f012a001dd3e36ab56d72f000003cda4c04ab56d72f012a79b5cbe36a800774f
noncomputable def c2355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81442451) c2355trl c2355trr
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ccf36b56d9b56b6ac0038000), (unpackWindows 6 3 5 0x2d1b12368da202440020000), c2355t⟩
theorem c2355tll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tll.values = true := by
  decide +kernel
theorem c2355tlr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlr.values = true := by
  decide +kernel
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461602105) c2355tll c2355tlr (by decide +kernel) c2355tll_closed c2355tlr_closed
theorem c2355trl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trl.values = true := by
  decide +kernel
theorem c2355trr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trr.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81442451) c2355trl c2355trr (by decide +kernel) c2355trl_closed c2355trr_closed
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 16492953217
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03fe0c0cc03f33c0f400fd000c000c103f04003e
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 17773113217
noncomputable def c2357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc103f43c1cf04fc1c304cc100c30300307cc1
noncomputable def c2357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc0200fb03ecff4ffd33f7cfd0ff7ffd
noncomputable def c2357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2357tll c2357tlr
noncomputable def c2357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfffe30cfc330ffb3fec3f8cfef3f8ffe
noncomputable def c2357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3fcfff330ffcff
noncomputable def c2357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2357trl c2357trr
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tll_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tll.values = true := by
  decide +kernel
theorem c2357tlr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tlr.values = true := by
  decide +kernel
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2357tll c2357tlr (by decide +kernel) c2357tll_closed c2357tlr_closed
theorem c2357trl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357trl.values = true := by
  decide +kernel
theorem c2357trr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357trr.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2357trl c2357trr (by decide +kernel) c2357trl_closed c2357trr_closed
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 17774713217
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03f80fd33f40c100c3c300f07cfd
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 3757761217
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fe00fb03ec3fb0c1330700100c30300304002
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 3758241217
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f00c3c00fe300cc3033c000830c2000c0c00100304003e
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 3758609217
noncomputable def c2361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12eadd1fc097c0000201012ea52b78004bd14ade0012fba2b7800002b74790bf2e002b78097c0072790000000006030438000180000147d1e4004b814ade0
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b8e4fe6125f000295b497e015ba5d0008a56e974002515ba5dbe08000e47497c2b7453d0000fa3c8040006e8f201e5f000014340026e8fa5d
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2361tll c2361tlr
noncomputable def c2361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x947d1af80022b746be000947c6ed80022b71bb625f801c9af8002000068e00080026ed897c6e8a56d25f0a5295b497c514a56dbe080000e0897e0071bb6
noncomputable def c2361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46a95b8d3011b456e34efc680038cb011bba3e34c046815b8d3012e056f11c04ba95bc47012e000309efcb8003c47012fba3f11c04bd15bc47
noncomputable def c2361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18924700803) c2361trl c2361trr
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 651762640237) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x28ada95b02b6add28fa0072dd1fba2a8a5294a029400280018000), (unpackWindows 7 3 5 0x4bf097c5f97012f7c100020000), c2361t⟩
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  decide +kernel
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361trl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trl.values = true := by
  decide +kernel
theorem c2361trr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trr.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18924700803) c2361trl c2361trr (by decide +kernel) c2361trl_closed c2361trr_closed
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 651762640237) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 3758625217
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004ff0ffc0cf000c0c30f0c3cf0
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cdc30700d0334ccd
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf8f3230c8332ccc803e
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ccf30ffb3fe30ccff3
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 3758689217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1c0f43c103070c1cf073f03fc0cf000c0c300fc3001
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc330ffb3fe303c03e03fb3fdc3f43fd00cb0fe
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 3758697217
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 3759361217
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100c80fe0f040c1c3070f000c00f0c0073c1
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 3759729217
noncomputable def c2366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007301030733000c0c300cc0f30
noncomputable def c2366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2cf340320cc80cdcf0700dcc370cd
noncomputable def c2366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2366tll c2366tlr
noncomputable def c2366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803e0fcb3f23fcb03e
noncomputable def c2366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c2366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2366trl c2366trr
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2366t⟩
theorem c2366tll_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tll.values = true := by
  decide +kernel
theorem c2366tlr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tlr.values = true := by
  decide +kernel
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2366tll c2366tlr (by decide +kernel) c2366tll_closed c2366tlr_closed
theorem c2366trl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366trl.values = true := by
  decide +kernel
theorem c2366trr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366trr.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2366trl c2366trr (by decide +kernel) c2366trl_closed c2366trr_closed
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 3759809217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fd3f043c1cf0703d0304ff0c0043f000c0cf0cfc30c1
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3fecff8c0f03f8ff200f83f203cb0f2cfcb0fe
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 3759889217
noncomputable def c2368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1cf0730103070c1ccc0f3000c0c300cc3001
noncomputable def c2368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc833203c83f20f373cdcc340cdc334032
noncomputable def c2368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2368tll c2368tlr
noncomputable def c2368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc3fecff8c33ccf80fe00fb03e0cfb0fe
noncomputable def c2368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3fccc0f33cc3f3cfccf0f
noncomputable def c2368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2368trl c2368trr
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2368t⟩
theorem c2368tll_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tll.values = true := by
  decide +kernel
theorem c2368tlr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tlr.values = true := by
  decide +kernel
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2368tll c2368tlr (by decide +kernel) c2368tll_closed c2368tlr_closed
theorem c2368trl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368trl.values = true := by
  decide +kernel
theorem c2368trr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368trr.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2368trl c2368trr (by decide +kernel) c2368trl_closed c2368trr_closed
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 3759969217
noncomputable def c2369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3073f000c0cf00fc0ff0
noncomputable def c2369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb3fd00cb0fd3f0703d03f43fd
noncomputable def c2369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2369tll c2369tlr
noncomputable def c2369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fe30cf0fe3fc803e03f83fe
noncomputable def c2369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0fcf3f33fccccf
noncomputable def c2369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2369trl c2369trr
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2369t⟩
theorem c2369tll_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tll.values = true := by
  decide +kernel
theorem c2369tlr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tlr.values = true := by
  decide +kernel
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2369tll c2369tlr (by decide +kernel) c2369tll_closed c2369tlr_closed
theorem c2369trl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369trl.values = true := by
  decide +kernel
theorem c2369trr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369trr.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2369trl c2369trr (by decide +kernel) c2369trl_closed c2369trr_closed
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 5037809217
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3302c30b0cd33040cdc008f30030433000c0c30ccc30c1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f333ccf330ccf33303f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 5037825217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc08c30203334c002330083330003040c30000c030300f0c000cd
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f0cc3c3c330cccc300f003f80cfe33308003e030f83033
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 5037833217
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033400c10330400cd00cc03330000c03030cc0c33330
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8c03e00cf8c33e03308ccc233334c00230308003e
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03330cccf333330ff83033033f8ccfe00ffb3033
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c30cfcc33c3ccfcc03c330f0f3cf3cf30c03f330f
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 5037889217
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04ff003043f000c0c30cfc30c1
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303c0fec3f803ecff7002c0f83fe
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 5037913217
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fe03cf800fe000f8c00203f08c03e003f400c1033073030000c0303003cc0c0fd
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33c300fcc03c33cfccfcc03f30cfcc303303ff8cffecc0cc3ff3
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 5038609217
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33e300f8033e300c80ccd33334003e033073330003040330000c330300ccc0c0cd
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccfcc33c3ccfcc03f3cf30c03c30cfcc3cf30330c3ccc3fe303f803fe0c0cc3cf3
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 5038625217
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f370320f340cdc3373cd0304ff0ffc0cf000c0c30f3c30c1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf33cf3fe30ccff3c3fb33e03fb03e3cc803e0cf83fe
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 5038689217
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04ff003043f000c0c30cfc30c1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303c0fec3f803ecff7032c0f83fe
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 5038697217
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb0fdc0c80fe3f043c1cf040c100c0c30c3040fd
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 5038713217
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8003e003f8c0fd000c3303000304c032
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f300f0cf3f33f333ff830330cfcc300f
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 5039409217
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cb032ccc83cd03370cdcf370c13fc00c13cc00300cc333033c0cc1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cff33ccccf3303f3fec3f83feccf803ec0f833e03f8c33
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 5039425217
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f0403cd03f343ff0000c030f0033c000c1
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c30330c03c00fe30fc8cff2000f80cfe
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 5039433217
noncomputable def c2382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f3400c103f0403cd00fc03ff0000c030f0cc3c33ff0
noncomputable def c2382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfe333f8cf3e003f8c0fe33fc8003e300c80cf230fc8c03e
noncomputable def c2382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2382tll c2382tlr
noncomputable def c2382trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff30c03c3f33cfccf33f30c0cf303330ff80ffe33ff80f33
noncomputable def c2382trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc33c3ccf0fc3f3f0f0c33f3ccf
noncomputable def c2382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2382trl c2382trr
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2382t⟩
theorem c2382tll_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tll.values = true := by
  decide +kernel
theorem c2382tlr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tlr.values = true := by
  decide +kernel
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2382tll c2382tlr (by decide +kernel) c2382tll_closed c2382tlr_closed
theorem c2382trl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382trl.values = true := by
  decide +kernel
theorem c2382trr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382trr.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2382trl c2382trr (by decide +kernel) c2382trl_closed c2382trr_closed
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 5039489217
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc10ff70c10f073c1cfc0ff000c0cf00fc00c1
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe30ccc0f03fb0fec0c803ec0f83fe
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 5039513217
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fe003f8c0fe000f8c03203fc8c03e00ff400c103f0730f0000c030f003fc0c3fd
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cfcffcc0ff30ffcc303303ff8cffecc0cc300f
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 6317169217
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340c1c304cc10cc333000c303030c0f30
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c2c3340c20c3730d03370c2
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe00cf03303fb0fec0f833eccf83fe
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0fcc3cf0fc3cccf3ccccf3303cf00f
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 6317249217
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cfc0ff00304cf000c00f0c3c03f0
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30b3fd030b03dcf04fc100f43fd
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2386tll c2386tlr
noncomputable def c2386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3fe00f80fec3fb3fe
noncomputable def c2386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c2386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2386trl c2386trr
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386trl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trl.values = true := by
  decide +kernel
theorem c2386trr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trr.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2386trl c2386trr (by decide +kernel) c2386trl_closed c2386trr_closed
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 6317761237
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb03303043c100c00f00c30cc2
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 6317761257
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cccc200c030c030403e
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 6317761337
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f8c033030f83fc2000f800fe0f30800c10c308030c000c00c3003c3033c2
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0c03cc3f333fcc3c0f303cccf330fcccc333330cc3c330ccccccf3
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 6317761357
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f80c3e003f83fc20f30833c2000f80f0200304030203c300030030c0030c0300430c2
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0f03c330f33fccccf330fcc300f0fccc333333ccc3c330c0cccc3330cccc0f3
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 6317761377
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f8c033030f83fc2000f800fe0f3080c020c3080f0c000c0030c0030433c2
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0c03cc3f333fcc3c0f303cccf330fcccc333330cc3c330ccccccf3
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 6317761457
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0fc3fb03e03fb033330b0c1330733c00c033c030403e
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 6317761477
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cccc200c033c030403e
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 6317761537
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf830c20cf083fc203cf000c1000c00cf000cf003c1
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3ccff30c03c330f303ccccf3033f8c0330c0ccc3f3
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2395M : Machine 4 := unpackMachine4 6317969217
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc10c340c1cc04f01c3073303cc0c3000c30300cc0301
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e03fb03e3f0803e0cf8cc20f080c203370cdc30b3c2
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2395tll c2395tlr
noncomputable def c2395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcf0f33ccc0f333ccc330ccc0330ffb3fec0cf333
noncomputable def c2395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c2395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2395trl c2395trr
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395trl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395trl.values = true := by
  decide +kernel
theorem c2395trr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395trr.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2395trl c2395trr (by decide +kernel) c2395trl_closed c2395trr_closed
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 6318049217
noncomputable def c2396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c0730103043f0cfc30f000c00f033c0ff0
noncomputable def c2396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0cfb3c233083c23f0b3fd030b33d3f0433d0ff70c2
noncomputable def c2396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2396tll c2396tlr
noncomputable def c2396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc0f3ccccf33c3cf03330cf3fec3f83fe00cc333
noncomputable def c2396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c2396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2396trl c2396trr
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2396t⟩
theorem c2396tll_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tll.values = true := by
  decide +kernel
theorem c2396tlr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tlr.values = true := by
  decide +kernel
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2396tll c2396tlr (by decide +kernel) c2396tll_closed c2396tlr_closed
theorem c2396trl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396trl.values = true := by
  decide +kernel
theorem c2396trr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396trr.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2396trl c2396trr (by decide +kernel) c2396trl_closed c2396trr_closed
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 6318561337
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb033f0300c100c000c3030cf2
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 6319361237
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb0330f300c100c000c0330cf2
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 6319361277
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cccf200c03cc030403e
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 6319361377
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff200f040f320c3c80fcc000c00cf000f3000c1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ccff30c03c3033003f80cfe300ccc3f3
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 6319361477
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30ccc0ff3f80fe33fb033f3c80c133c8ffc00c03fcfff003e
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 6319569217
noncomputable def c2402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f34fc10f073c103340c1c30733000c03303cc0cc1
noncomputable def c2402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fec0f833eccfb3f23fc8cf203cb0f20fc803e
noncomputable def c2402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2402tll c2402tlr
noncomputable def c2402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f303cf0f333cc333cccf033cff803330ccf33
noncomputable def c2402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c2402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2402trl c2402trr
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2402t⟩
theorem c2402tll_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tll.values = true := by
  decide +kernel
theorem c2402tlr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tlr.values = true := by
  decide +kernel
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2402tll c2402tlr (by decide +kernel) c2402tll_closed c2402tlr_closed
theorem c2402trl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402trl.values = true := by
  decide +kernel
theorem c2402trr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402trr.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2402trl c2402trr (by decide +kernel) c2402trl_closed c2402trr_closed
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 6319649217
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ec3c8cf2cff4fc10ff40f20f040c1c3073f000c03f03fc33c1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003f03330cf3fec3f83fe00cf00f
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 8878881397
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cccfe00cfc3330f80f200f8c0c00c000c03040fe
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 8877441457
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203070c1330703c00c303000f0c01
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0fec30803ec0fb0fe
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 8878241457
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30cc0c100c003c3007002
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 8879841457
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80c1c304cc10cf333c00c003cc0f0c01
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cccf3303c3fec0f80fec3fb3fe
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 8878881597
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f83f200f833e30f033c00c033000f00c1
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cf0ffc3c0cf33ccc0f30ccf3303cfc0f
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 15276809397
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c30c030ccd
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 15276809597
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33cc0c1333703c00c3c30f0f003e
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 15278257217
noncomputable def c2411tll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x5cb0d00000080653ae5800006343d0865000000050355b4140000008010000000000c2005d2b6800000140d48e9b9d50c61be1d3d8a0030f46580011b9d50c61be1d2b3e0000006000000000000018002192a000000600089e2800c3d1960ca014000000801
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x48e9e861e8d745500a08000000c0248e9c1d50c5643562474a18c370dd0011c1d50c564340044e187a35d1574e16063aa12315c2c480031d74a108e16063aa123142275c0030f588d0010c80000d015523a5600003687d74f57000c3d623400008a18c370dd
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 138175076507202621) c2411tll c2411tlr
noncomputable def c2411trl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x5891d00004d5b380041a000001203001139d50c5f2e9624740000666765891d0f2d05eab923a7a754317cba4eb96000c7541a800008000093236000020f2d053998219400030f2c2a58688000000300800008000001a0e74ada000c3cb0a9eae580031d506a
noncomputable def c2411trr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x44e187968b0748e9e861e5a2c1d23a561879682d3089d7063aa18acdd3d5c18ea862b35891d2862f9bbdd23a56000003e4f0010c861e5a0a0c00432000002a2756d05000018784d23a6600000261b5cb0d000018e90c00008a18be6e9f
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 56859319685488147) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 117270061927894018) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 7 0x1d50c431d500031d0c3cb000c3c0000c00000), (unpackWindows 21 3 7 0x91d3d5891d2474e000470e95b474f57044eb9d385811c2c7ab96275cb123a560022770b1204328172c340021956d051940280000800000), c2411t⟩
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  decide +kernel
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 138175076507202621) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 56859319685488147) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 117270061927894018) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 15279377217
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ec034ccd00c80fe
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 15276849257
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300c30ccd
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 15276849457
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3f03f803ec0fb0fe33040c1c30433c00c3c30ccf0ccd
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 15277017217
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc003e0c3340302003f800c100f0400f0000c0f03003004030d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 15277177217
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c0fc0302000f800fe00304030d000c0f0300300430cd
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 15277337217
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc303f00308003e003f8030d0c3340c01000c0f030003040302
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 15277817217
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3340f0d0c33400c13ffc00c0100c34fcf03fcc0f0f03f0c000303c0c00c303ccc0f3f0
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0f0fc333f0fccc3c330cccc303f033f80c3e003f80f020ff340302000f83033
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 15278137217
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3430cd0f334030d0300400c103c34f3f03c3c0fcf03ccc000303c0c0fc303fcc0fff0
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccfc3f330f0cc33330c0fc0cfe030f800fe03c080002030080302000f83033
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 15278297217
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0f03f3c0f330000c0f0303f0c0ff30
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff343ccd0cf340f0d0300400c100c3430cd
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc00fe033f8003e03c0800c2033080c3e
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3c3f0ccfc3f330f0cc03330cccc303f
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 15278777217
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d0c33430c1cc304030d0f0073c01000c0f0300300400c1
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc3033cc0cc303f300f800fe00cc8c332000f8c0fe
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 15278937217
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29b0739cd54d6c1ce7356b5ae739cd40a6b9ce735535ae739cd400541ce735000107394a40000ed05110000e7394a5b3a80001800000000060093a80001800000000c80400539ce735
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad98003b5500080001239ad6807684d000801da1354d6807684d0126000ed540a68ed0735535a3b41cd54d6da0e73500156839cd40a6da0e7356b5b6839cd5ad68ed0735
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844354803509) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156839ae80a6da0e6ba535b0739ae800541ce6ba029b0739ae9ad6c1ce6ba535ae739ae800539ce6ba029ae739ae94d680079a66b5a000123800200079a66b5a001e699ad6b9ce6ba
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x498000a9f6b660002a7c0448000383029a000db69ad680036da6b520000e0c00500766c2535a01d9b094d68ed06ba6b5b6839ae80a68ed06ba6b5a3b41ae9ad680766c2
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432063370938) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431968941198) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87685a0e839ce7380018000), (unpackWindows 8 3 5 0x6b66024dad6a9ad029a00280020000), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844354803509) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432063370938) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431968941198) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 15279417217
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc340f0d0300400c100f04fcf03cfc0f0f0000c0f030033c0fff0
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0cfe0c0cc303f03cc8003e0cf343fcd00cc800fe
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 15279737217
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc303f000f803f203fc800fe00cc8030d0c3340c01000c0f030003040cf2
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 15279897217
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f033cc0ff3003f80ff2000f8303300cc8030d0c3340c01000c0f0300030403f2
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 15276865237
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfb33e00f8ccdf33703e33040c1c307c3000c3030f033cc1
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf330cccf330ff3fe3ffb0fefcf80fe0ffbffe
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 15276865337
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff33ccc3f0ff833e03f8c333337c0c030400c00c3c30303003e
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 15276865357
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff30cc0fe0ff8cf300f8c0d3337c0c00c3c30030433e
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 15276865377
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03f833e30fbc3e3cf8ccdf337c0c00c3c30030403e
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 15276865397
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33ccccd00fbc0c00c3c30030433e
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 15276865437
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf803e0cf8f3e0304ccd00c3c30f0f3ccd
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3ccc3f33fcc330ff8ffefff8cf3
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 15276865497
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0cf8f3efcf8ccdf337c3c00c3c30030403e
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f30cfc330ff8ffefff8cf3
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 15276865537
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff330fccff0ff8c3300f833e03f8cf3
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 15276865557
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33ccccd00fbc3c00c3c30030433e
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 15276865577
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03f803e0cf8f3e0304ccd00c3c30f0f3ccd
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3ffff8c33f3f83fe3ff8cf3
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 15276865597
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33ccccd00fbc3c00c3c30030433e
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 15277193217
noncomputable def c2437tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00f3c033f03cfc0ff30000c0f0303f0c030f0
noncomputable def c2437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f343ccd00f340f0d00304000d0303430cd
noncomputable def c2437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2437tll c2437tlr
noncomputable def c2437trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc0cfe000cc0c3e003080cc2000f800fe
noncomputable def c2437trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc303f0f0cc0f330fccc3c3f
noncomputable def c2437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2437trl c2437trr
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2437t⟩
theorem c2437tll_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tll.values = true := by
  decide +kernel
theorem c2437tlr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tlr.values = true := by
  decide +kernel
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2437tll c2437tlr (by decide +kernel) c2437tll_closed c2437tlr_closed
theorem c2437trl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437trl.values = true := by
  decide +kernel
theorem c2437trr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437trr.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2437trl c2437trr (by decide +kernel) c2437trl_closed c2437trr_closed
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 15277513217
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c10c33433f0000c0f0300c3c03ff0
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc303f00cfc303303308003e003f80f33
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 15277993217
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f330c0fc00fe03308003e0c0cc03cd0030430cd0f3c000303c0c030f000c0400c2
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 15278153217
noncomputable def c2440tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00c3c0f0f00f3c0f330000c0f0303f0c0ff30
noncomputable def c2440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0f33403cd0cf3400c13cfc03ff03ffc030cd
noncomputable def c2440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2440tll c2440tlr
noncomputable def c2440trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033030f800fe033f80cc2000080c0200c08003e
noncomputable def c2440trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f00cfc333f03cfc303f0cccc0f330fccc3c3f
noncomputable def c2440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2440trl c2440trr
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2440t⟩
theorem c2440tll_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tll.values = true := by
  decide +kernel
theorem c2440tlr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tlr.values = true := by
  decide +kernel
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2440tll c2440tlr (by decide +kernel) c2440tll_closed c2440tlr_closed
theorem c2440trl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440trl.values = true := by
  decide +kernel
theorem c2440trr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440trr.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2440trl c2440trr (by decide +kernel) c2440trl_closed c2440trr_closed
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 15278313217
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f03ccc303f0c0cc003e003f8033300f3400c10c33430f0000c0f0300f3c00cc2
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 15278793217
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400c10cc343f0d0fcc030f0000c0f0300ccc03cf0
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f330c0fc0c3f003f8303300f340cf2000f80333
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 15279113217
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34fff00030430cd0cfc0f3f0000c0f0300c3c03ff0
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f003f830330ff340cf2000f80f33
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 15279593217
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33403cd3ffc000c100f0433f03cfc030f0000c0f0300f3c03ff0
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0f330c0fc033f003f80cfe0ff340cf2000f83033
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 15279753217
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f330c0fc00fe03fc8003e0c0cc0cf20c33403cd0f3c000303c0c030f00030403f2
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 15279913217
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c830cd00f343cf0000c0f0300c3c000c1
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0ff30c0fc0f33000f800fe0c0cc03f3
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 15278337217
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffcfe03f8cfe30cf00233f7cfd0304030f0c3c01f0f403e
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 15279457217
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1f0f7cf000c3c3033c3c01
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cf0320ff4ffdfff403e
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 15276929277
noncomputable def c2449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300f30cfd
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2449t⟩
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  decide +kernel
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 15276929457
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300ff0cfd
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 15276929477
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30ccc3f33f803e03fbcfe33f7ffc03043fc00c3c303ff3cfd
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 15276945237
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00f8cc1f304cfdf0300c100c3030f0c30c1
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccffcff8ffe03fb0fe0ffbffe
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 15276945337
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe30cfc0c030400c00c3c303030cfd
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 15276945357
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fe30ccc3d33f7c0c00c3c30030403e
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 15276945377
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f803e30fbc3e0304cfd00c3c30f033cfd
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfffff8c33f3f83fe3ffbc33
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 15276945397
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe0ff8c330304cfd00c3c30f03003e
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 15276945437
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfffff83fe3ff8c3300f8cfdf3f7c3c00c3c3003040fe
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 15276945497
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef3f403e03f80c100c3c30f0f0cfd
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 15276945537
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccc3f33fc0fe0f04cfd00f83fe
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15276945557
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe0ff8c330304cfd00c3c30f0f003e
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15276945577
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef3f403e03f80c100c3c30f0f0cfd
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc330ff8ffefff8c3f
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 15276945597
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe0ff8c330304cfd00c3c30f0f003e
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 15276953237
noncomputable def c2463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff30cc0fec3f8c3f33f40c1c30700c00c3c30333003e
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2463t⟩
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  decide +kernel
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 15276953277
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff30cc0fec3f8c3f00fb0c133f4ccc00c3c30030703e
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 15276953297
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe03ff830fd303f7c0fd000f8f0ccfc330f030000c330300c33000c1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03fff00fc303f0cffcf3f3fcfcc30333fffbfffe0cfccc03f
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 15276953337
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fccf33fccf3f30cc0fe0ff803e33f4ffd0cf8f33
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 15276953377
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe3cfbf3ef0f803e30f833e33f7ccc0307c0c00c3c303333cfd
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff33ccc33f0ccffef3f83fefffbcf3
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 15276953437
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30cc03e03f8c3f33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 15276953477
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33f7cfd00fbcfc00c3c3033f00c1
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffc3333fbcfe30ccc3f
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 15276953497
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fc0fe30cfc3ff3f40c133f4cfc00c3c30f3f003e
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 15276953537
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fccff0ffc3fe33f403e03f8c33
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 15276953577
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f8cfdf3f403e33f3cfc00c3c30f0f00c1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ccc3f0ff8ffefffbc3f
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 15276953597
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0fe30ccc3f0304cfd00c3c3033f003e
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 16557825217
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f00dfc03430cd3c007f001000c0f030fc0c000c1
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33e00cf8333e3ccf8f03ef0008003e0c0fbf03e
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333cffbf3fe0c0cc03fe0c3f8f0fefc3f833fe
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fc303f0c3ccf0f3fc3ccf03f
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 16557833217
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002cc30430cdcc33400c1000c0f0303c00430c1
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0c0ff303f00cfc3033300f800fe303fb3033
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 16557905217
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf800fefc3f430fd3c3f7c0023c0f7f00100307f030000c0f0303c007f03d
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0c0fcf03f0c3fcf3fefcff803fe3c3fbf0fe0cff83033
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 16557913217
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f00ffc003e003f830330030430fd000c0f0303c007c002
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 16558241217
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f8c33f0cc03e03f80c100c3c01c008cfe
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 16558625217
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03070c1f034ff0ffc0cf000c0c30f3c3c01
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fb3323ccbf32ff370320f373cd3f34332
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffef3f83fecff80fec3f8f3e0cfb33efcf8cfe
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3fcfff3f0cccf3f3ccc3f
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 16558633217
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfef03fbc032000fbc03e00307f0c1000c330303c007c0cd
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff3330c0ff303f0c0cf3033cf3f8fcfeff3f8f333
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 16558697217
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 16558713217
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fcf3ff0c0cc00fe0fff8f3f3f00cbc0fdfc3f4f001000c3303000304003e
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 16559425217
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf37f00d3c337f0cd3c007f001000c0f0f0fc3c000c1
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3effcfbf33e03cf83f3efc0f8333ef00c8003e3c0f8f33e
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033fc0cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0fffc3fc33fffcfcc303ffc3cc33f33cfcff03f
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 16559433217
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3733c10cf3400c1000c0f0f03c00433c1
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff303f03cfc3033000f800fe303f8303f
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 16559465217
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc3330fccfe00f80fef3fbffd0ff4ffdf00403033c3cf00307032
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 16559505217
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83f23ff7cfd0ff7ffd0f07c010307cf000c0cf00fc3c3d
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefffbcfe03f8cfe0ff8c33
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 16559513217
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff7c010307cf000c0cf00fc03c1
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc330fcc0fe0fc803e0ff8c3f
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 16559689217
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbcc1f03703203070c100c3030f004cc1
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30ccc3f0ffb3fec0f80fec3f8ffe
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16559849217
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fbcc1f03703203070c100c3030f004cc1
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3ccc3f3ffbffec3f83fecff8c33
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 17837761257
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c33c0fbc0200f80fe33040c1c304c0c00c3030c004002
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 17837761297
noncomputable def c2491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02330bf0c0307c02f03030c00c03303030f0c
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ffbf3e03f8cfe00fbc3e0f08fc2ff0833e
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2491tll c2491tlr
noncomputable def c2491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3303cf0f3f0cf333fffb03330ccf33
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3fcfccff3ffccf3f
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tll.values = true := by
  decide +kernel
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491trl.values = true := by
  decide +kernel
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 17837761337
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c000c3033c02
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 17837761377
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c0c030403e
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 17837761397
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023c33f0c0304c0c00c03300033c0c
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f833efcfbcc23c0bf02030803e
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccfffef3f83fe3ff8033
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33ffc3ff3cc03f30fcf3f
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 17837761537
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0304ffcfff03c1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe30cfcfe03f8cfe0ffbc33
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 17837761577
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c3c030403e
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 17837761597
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe00f8c3ef0f80c100c0c3cf0f3c02
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff3f8c33f0cfc3f
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 17838625217
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80fef0f833e3cfbccdf0c80c100c3c30333403e
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 17838697217
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e3ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc3fe33fbcfefff8c3f
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 17838705217
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803ef0f80fe33f7cfd00c3c300307c32
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 17838713217
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff3f8c33f0fc0fef0c803e33f4030f0c00c1f3f4cfe
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 17839361337
noncomputable def c2502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c3333cccf03030c00c000c3030f0c
noncomputable def c2502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3ef3cbff20307c32fcc803e
noncomputable def c2502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2502tll c2502tlr
noncomputable def c2502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf3fff8c33f3f83fe3ffbc33
noncomputable def c2502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2502trl c2502trr
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502tll_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tll.values = true := by
  decide +kernel
theorem c2502tlr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tlr.values = true := by
  decide +kernel
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2502tll c2502tlr (by decide +kernel) c2502tll_closed c2502tlr_closed
theorem c2502trl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502trl.values = true := by
  decide +kernel
theorem c2502trr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502trr.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2502trl c2502trr (by decide +kernel) c2502trl_closed c2502trr_closed
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 17839361377
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0cf8f3efcfbc3200fbccc00c0ccc0307c3e
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f30cfc330ff8ffefff8cf3
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 17839361397
noncomputable def c2504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fccbfcc03043c1f3303cc00c03f03330fcc
noncomputable def c2504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833efcf80feffc803e33cbcf23fcbc3e
noncomputable def c2504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2504tll c2504tlr
noncomputable def c2504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c2504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c2504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2504trl c2504trr
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504tll_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tll.values = true := by
  decide +kernel
theorem c2504tlr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tlr.values = true := by
  decide +kernel
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2504tll c2504tlr (by decide +kernel) c2504tll_closed c2504tlr_closed
theorem c2504trl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504trl.values = true := by
  decide +kernel
theorem c2504trr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504trr.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2504trl c2504trr (by decide +kernel) c2504trl_closed c2504trr_closed
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 17839361537
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e03043c1f0c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc3fe33fbcfefff8c3f
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 17839361577
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe00fbc3e03f80c100c0cfcf3f3c32
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 17839361597
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffcfe30cfc3f03fbc3200fbcfc00c0cfc0304cfe
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 21677121377
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cc30200c00cc030403e
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 21678721377
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cc1f3040c100c00ccc3330c1
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cf03e3ccbf3200f80fe
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 21678881397
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04fcc0304ccc00c00f003303cc
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfe0ff8f3e00f8c3e0cf80fe
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 21676865437
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337ffc0ff0ffc03040fc33f0c3c00c3c30f0f3cfc
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf330cccf330fc3fe3ffbf3e0cf8f3e03fbffe
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 21676873437
noncomputable def c2512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c2512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c2512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2512tll c2512tlr
noncomputable def c2512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fe0ff803ef334fcdff3433e
noncomputable def c2512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33fc33f33ccff330fcf3f
noncomputable def c2512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2512trl c2512trr
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tll_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tll.values = true := by
  decide +kernel
theorem c2512tlr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tlr.values = true := by
  decide +kernel
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2512tll c2512tlr (by decide +kernel) c2512tll_closed c2512tlr_closed
theorem c2512trl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trl.values = true := by
  decide +kernel
theorem c2512trr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trr.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2512trl c2512trr (by decide +kernel) c2512trl_closed c2512trr_closed
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21676945437
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccff0ff8ffef3f403e03fbffe
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 21676953437
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33fc3ff03f83fe33f7cfd00f8c33
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 21678881597
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f043f233f03fc00c03f003f0ffc
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffe30cfc3f
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 25518561277
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff80fec3f803e3fcbff2c0f83f203070c13f300303333cccff333f2
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffcc3f3fcfff30fccffefff8c33cfcc0ff
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 25518561477
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfefffbc3e03f8cfe03043f200c0cfc3ff003e
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 2543361257
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c000c00c303003c0001
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fe3f0403200fb0fe
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 2543361277
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c000c00c303003c00c1
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00c803ec0fb0fe
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 2543361357
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f0700103070c1c3c000c00c303003c0001
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fe3f0403200fb0fe
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 2542241457
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c3007002
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 2543681457
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf033f0cfcff803e0ff8c33c0c80c1c30703c00c003c3004cf2
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 2540801537
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c003c
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe3f0403ec0fb0fe
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 2541761577
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3083fc030433c00c033000f00fc
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 2543361577
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040fc130ff00ffc33ff0c03c303f00ff0000c003f0000f003fc
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0c0cc00cf0c33c003e00ff80ff20c3c833f20ffc80ffe
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 2543521577
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c303000f30c1
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fec3c803ec0fb0fe
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 3823425217
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd00f0433c1ccf04c001000c000f0303c000c1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c300fcc03cc0fec00c8003e003f83033
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 3820889297
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc0ccc3333cc03d03f4c0c00c0c30030403e
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2529M : Machine 4 := unpackMachine4 3820889537
noncomputable def c2529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303c03fc03ff00c0f003f0000c03030cc0c033f0
noncomputable def c2529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff00ffc33ff033fc303f330fc30ff333fc
noncomputable def c2529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2529tll c2529tlr
noncomputable def c2529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff4c03d003040fc1000f400fd
noncomputable def c2529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c3033000f803fe03ff800cf
noncomputable def c2529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2529trl c2529trr
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2529t⟩
theorem c2529tll_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tll.values = true := by
  decide +kernel
theorem c2529tlr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tlr.values = true := by
  decide +kernel
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2529tll c2529tlr (by decide +kernel) c2529tll_closed c2529tlr_closed
theorem c2529trl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529trl.values = true := by
  decide +kernel
theorem c2529trr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529trr.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2529trl c2529trr (by decide +kernel) c2529trl_closed c2529trr_closed
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 3821089217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe000803e03f8c33
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 3821249217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00f0c3c3001
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00f400200fb0fe
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 3821409217
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe000803e03f8c33
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 3821569217
noncomputable def c2533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff0c004cf000c00f0c3c03f0
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d0f073c13f0703d
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2533tll c2533tlr
noncomputable def c2533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300ccc3303cc3fe00f80fec3fb3fe
noncomputable def c2533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2533t⟩
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tll.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tlr.values = true := by
  decide +kernel
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533trl.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533trr.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 3821889217
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c300100c303003c00c1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fe00f400200fb0fe
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 3822049217
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00f0c3c3001
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00f400200fb0fe
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 3822209217
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fec008c0200fb0fe
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 3822369217
noncomputable def c2537tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304ff0c0040c133c03f000c00f0c3c33f0
noncomputable def c2537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3f43fdcff703dcf04fc100f40fd
noncomputable def c2537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2537tll c2537tlr
noncomputable def c2537trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3303cf0f3cff803303fb0fe0ffb033
noncomputable def c2537trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c2537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2537trl c2537trr
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2537t⟩
theorem c2537tll_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tll.values = true := by
  decide +kernel
theorem c2537tlr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tlr.values = true := by
  decide +kernel
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2537tll c2537tlr (by decide +kernel) c2537tll_closed c2537tlr_closed
theorem c2537trl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537trl.values = true := by
  decide +kernel
theorem c2537trr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537trr.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2537trl c2537trr (by decide +kernel) c2537trl_closed c2537trr_closed
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 3822689217
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f4fc100f43c103070c1cf04ff00fc33f0c3c003030c00f033c3001
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfc33cccf303f3fe30cc0cfc3f803e03fb3fdc3f43fd00c83fe
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 3822849217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c004c0100c00f0c3c00c1
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00cb03200fb0fe
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 3823009217
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cf00f80fe00c8c32f0cb0fe
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 3823169217
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe00c803e03f8c33
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 3823489217
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe00c803e03f8c33
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 3823649217
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe00c803e03f8c33
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 3823809217
noncomputable def c2544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0073f03fc0cf000c00f0c3c03f0
noncomputable def c2544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f4fc1c3043c1cf0403d
noncomputable def c2544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2544tll c2544tlr
noncomputable def c2544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8ff200f83f200c80f2c3cb3f2
noncomputable def c2544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f0cf333cc0f0ffb3fe30cc0cf
noncomputable def c2544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2544trl c2544trr
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2544t⟩
theorem c2544tll_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tll.values = true := by
  decide +kernel
theorem c2544tlr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tlr.values = true := by
  decide +kernel
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2544tll c2544tlr (by decide +kernel) c2544tll_closed c2544tlr_closed
theorem c2544trl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544trl.values = true := by
  decide +kernel
theorem c2544trr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544trr.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2544trl c2544trr (by decide +kernel) c2544trl_closed c2544trr_closed
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 3823969217
noncomputable def c2545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff0c004cf000c00f0c3c03f0
noncomputable def c2545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d0f073c13f0703d
noncomputable def c2545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2545tll c2545tlr
noncomputable def c2545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330cc0f3c3cc3fe00f80fec3fb3fe
noncomputable def c2545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3fccc0f033cccf
noncomputable def c2545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2545trl c2545trr
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2545t⟩
theorem c2545tll_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tll.values = true := by
  decide +kernel
theorem c2545tlr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tlr.values = true := by
  decide +kernel
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2545tll c2545tlr (by decide +kernel) c2545tll_closed c2545tlr_closed
theorem c2545trl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trl.values = true := by
  decide +kernel
theorem c2545trr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trr.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2545trl c2545trr (by decide +kernel) c2545trl_closed c2545trr_closed
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 3821905217
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080fd0ff403d00c0330030433d
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 8940801217
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3333ccff300f833e00c03300304c33
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 10220961237
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c000c0c040c2
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 10220961257
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c200f8c330c040c100c000c0004002
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 10220961277
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e30cc0c100c000c0c04002
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 10220961297
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c040c100083cc00c000c0330001
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f300f803330cc3f3
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 10220961337
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c000c0c040c2
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 10220961357
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c200f8c330c040c100c000c0004002
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 10220961377
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e30cc0c100c000c0c04002
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 10220961397
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80c103083c203303cc00c000c0c30301
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f33fcc0cf3ccc0f300ccc330ccccf3
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 10220961457
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf30cc0cfc30b002030803e03073013c04c0100c003c0c070c1
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 10220961477
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c303000f3301
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc33033c03e30080c2c30b03e
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 10220961497
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c0c040c2
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 10220961557
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c0c040c2
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 10220961577
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c0c040c2
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 10220961597
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3033cc330f0803e03cc30103040fc00c003c0ff00c2
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 10221129217
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc00d00c030103040c2
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 10221281217
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3303040300c040c2
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 10221761217
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f80c20f0830100c0330030433e
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 10222561237
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc33033c03e03cb0f2c0fb0c13c040c10c04030c0c0c0ccc04cc1
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 10222561337
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e30cc30100c000c30300c1
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 10222561377
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c0c0c0c040f2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 10222561597
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c0c3c0c040f2
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 10222729217
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc33033c03e03cb0f2c0f8cc103070c1cc04030c0c03013c04c0d
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 10222929217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc3f3e0c0cc3c3e0c0f80c3e0ccf80cf203c3400f2003040030030c0030100c34003e
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0f33c33cf0c33cfff30033c0ccf3f3ccff333c3ccf3333f0cc33330fcccf3f3
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 10223009217
noncomputable def c2571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4003d030f4033d00c0400c1000c000f0033c003c1
noncomputable def c2571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc3f3e003f80cfe030f83c3e033c8003e0c0f8333e
noncomputable def c2571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2571tll c2571tlr
noncomputable def c2571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33cccc3f330f0ccfc330ccccff33
noncomputable def c2571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0333c3ccf0cf3c00cf0f03c330f0fc3c30cf
noncomputable def c2571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2571trl c2571trr
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2571t⟩
theorem c2571tll_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tll.values = true := by
  decide +kernel
theorem c2571tlr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tlr.values = true := by
  decide +kernel
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2571tll c2571tlr (by decide +kernel) c2571tll_closed c2571tlr_closed
theorem c2571trl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571trl.values = true := by
  decide +kernel
theorem c2571trr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571trr.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2571trl c2571trr (by decide +kernel) c2571trl_closed c2571trr_closed
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 11501121217
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cc0cf0c08030030403e
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 11502577217
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33033c3320f3403200f80c10034cf000c0c3000040cd
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 11502657217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f7c010304cf000c0c30f3c30c1
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cffcc803e30cc332cccbffdcff4ffdc0c8f32
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 11502721217
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0fbf3200f8c33cccbcc10ccb0c100c00c13304f32
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 15341761257
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03e000803e30cc0c1c304c0c00c3030c004cc1
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 15342241277
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f8c3303040303033002
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 15343681277
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ff8c33f3cb03233cbc0c00c0c0c030403e
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 15343841277
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcc3333cf0ff00fb0c1c0c8ccc00c0c0c030703e
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 15340865437
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80c13337ccdf0f0cfc00c3c3030f3cfc
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3ffccf33cfbf3e30cfcf3
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 15340945437
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ff8c33f3f40c133f4c3c00c3c30f0f003e
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 15342241457
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3303fc0c1c00bc3c00c0c3cf00403e
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 15343681457
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffffe0ff8ffe30cfcf2c0c8cf2f00403030f3c3c030403e
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 15341441477
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc0200fbc3e33f3cfc00c0c3cf0f00c1
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0cccf3f3cccff
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 15340801537
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff00ffc3c3f003fc0cff0f03c003f00ff0000c003f00c0f030fc
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff000f803fe3fff000c103f040ffe
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 15340865577
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfefcf80fe0cfbccd00f8f3e0304cfcf3f0c3c00c3c30f0f0ccd
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fccf3f3cfffe0ff8ffe30cfc3f
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 15340945577
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbcfd00f80fef0f00c100c3c3030f0cfd
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fcc330ff8ffefff8c3f
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 16620993217
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f30cccf303fc03e3337002c30403030040c13037033
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 16622593217
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334ccd03070c100c0c303004c0d
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fc0ccc3333cf03f
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 16620849437
noncomputable def c2590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3333ccff300f833e33343cd3f34c33
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2590t⟩
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 16620889297
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf330cccf303fc03e33f7cfd0304030f0c3c0c30f7033
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 16620889537
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff00ffc0fff0f3fc00ff033fcfcff0f0fcfc0f030fc03fc000303c0c3f0303c0f3f0fc
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc30ff0cffc303300ff80ffe003fcfffd3c3f4f3fd3c0f400c103f04303d0c3f4003e
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 16620929337
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43cc00c033003300c1
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3300f833e30cccf3
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 16620929437
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e30cccfdfff00c130f7cfd
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 16620929537
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04303d03ff03ffc0030430fc00ff00ff0000c003f0003f033fc
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 16621097217
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcf04fc1ff070c100c3c0103043c1
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f700200fb0fe
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 16622697217
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c100c0c30f0043c1
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f703200fb0fe
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 16621905217
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfef0008003e3c3f7f03d0c3f7f0fd0c0f7f00100307f030000c0f0303c004f03d
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff003fcf03ffc0fc30ff0c0ccf3fefcff803fe3c3fbf0fe0cff8303f
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 16623505217
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff70320ff7c3df3f4ffd0f07c010307cf000c0cf00fc0c3d
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3f03ffcff30ccffefffbcfe03f8cfe0ff8c3f
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 21740825257
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3fc003e00ff83033003040fc1000c003f000f3000cd
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 21740905257
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fc30330c0f803fe3c0cc0fc1003f403cc000c003f000304003e
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 21741121377
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccff30cc0fe0ff8c3f0c080c10f040cc00c03f00f3003e
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 21742881377
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c03f00333ccc
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf803e0cc8cf23fcbc3e
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2603tll c2603tlr
noncomputable def c2603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3ccc33f3f83fefffbc33
noncomputable def c2603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2603trl c2603trr
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603trl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trl.values = true := by
  decide +kernel
theorem c2603trr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trr.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2603trl c2603trr (by decide +kernel) c2603trl_closed c2603trr_closed
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 21740865437
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8ccdf3340c13ff3ffc0f07cfc03f0cfc30f0030f0c03f0f0f03fc
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff03ffff330fccfff3ccc3333cc0fe3cfbf3e0ff8ff3
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 21740945437
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30fc0fff3fcffefff80fef3f403e0ff8c33
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 21740825457
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc00ff303fc3033300f803fecc0cc0fcd03f0430cd00ff0003000fc033f000304003e
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 21740905457
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f400c103f0430fd0cff0f3fc000c003f000ff3f3fc
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc00ff0c3fcf0ff00ff83033000f8f03efc0fbf033
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 21740801477
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80fe00f80c10f04c3e3ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fc0fff3fcc33f0ccffef3f83fefff8c3f
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 21742881577
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f043f233f03fc00c03f003f0ffc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff30ffc3f0ff8ffe30cc0ff
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 23020977217
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff00f80fe30cc00d03340c100c00010f04002
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 23022577217
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc0fe00c803e30cc3c1003400100c0c3003040cd
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 23021057217
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcf04fc1ff070c100c3c0103043c1
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f700200fb0fe
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 23022657217
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c100c0c30f0043c1
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f703200fb0fe
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 24302561277
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fbff200f8c33cfcb0c10fcbccc00c0ccc0304ff2
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 24302561477
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfffe30cc0ff0ff803ef0f80c100c0cfc0fc8ffe
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
