import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1508M : Machine 4 := unpackMachine4 14095668687
noncomputable def c1508tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a9e0456330b1780004207c5e0001080aa781158cc000b59b6270aa78000420000000004000028000408000a0436271ea78000420
noncomputable def c1508tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x869500000008a0400021a72810001369ca04b17d6758cc7c5e0456330aa7d6758cc7a9f59d6331f17d6758cc
noncomputable def c1508tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762223614156) c1508tlll c1508tllr
noncomputable def c1508tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14f522b3abd53e20022af62f88008abd01548aceaf62f50008abd00013acda540550008abd53d40022af40588008abd
noncomputable def c1508tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f8ceb3abd8bd53aceaf4058ceb3abd53e33aceaf40554eb3abd01628aceaf54f8a2b3abd8be28aceaf54f54eb3abd
noncomputable def c1508tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2402265283261) c1508tlrl c1508tlrr
noncomputable def c1508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36386453) c1508tll c1508tlr
noncomputable def c1508trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea7d6759aa7c5e04566a8002d6759aa2a9f59d66a9ea781159aa000159b4e0800281159aa2a9e04566a8b1781159aa
noncomputable def c1508trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea7d6755467c5e0455518002d6755462a9f59d5519ea781155467c5f59d66a800281155462a9e0455518b178115546
noncomputable def c1508trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762313136554) c1508trll c1508trlr
noncomputable def c1508trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f880087d753d40021f5e2f500087d753e20021f5c058ceb37b77c5f59d551805880087b701628acdedc05500087d7
noncomputable def c1508trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f8ceb37d753d53acdf5e2f54eb37d753e33acdf5e2f8a2b37d753d48acdf5e2f522b37d753e28acdf5c0554eb37d7
noncomputable def c1508trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22853400535) c1508trrl c1508trrr
noncomputable def c1508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762313135430) c1508trl c1508trr
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1102722) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacea0456759a2b3acda04340040000), (unpackWindows 12 3 5 0x8be2a7c4058be2f2c5ef53caa7c5ea53d402a80028000), c1508t⟩
theorem c1508tlll_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tlll.values = true := by
  decide +kernel
theorem c1508tllr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tllr.values = true := by
  decide +kernel
theorem c1508tll_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762223614156) c1508tlll c1508tllr (by decide +kernel) c1508tlll_closed c1508tllr_closed
theorem c1508tlrl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tlrl.values = true := by
  decide +kernel
theorem c1508tlrr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tlrr.values = true := by
  decide +kernel
theorem c1508tlr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2402265283261) c1508tlrl c1508tlrr (by decide +kernel) c1508tlrl_closed c1508tlrr_closed
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36386453) c1508tll c1508tlr (by decide +kernel) c1508tll_closed c1508tlr_closed
theorem c1508trll_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trll.values = true := by
  decide +kernel
theorem c1508trlr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trlr.values = true := by
  decide +kernel
theorem c1508trl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762313136554) c1508trll c1508trlr (by decide +kernel) c1508trll_closed c1508trlr_closed
theorem c1508trrl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trrl.values = true := by
  decide +kernel
theorem c1508trrr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trrr.values = true := by
  decide +kernel
theorem c1508trr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22853400535) c1508trrl c1508trrr (by decide +kernel) c1508trrl_closed c1508trrr_closed
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762313135430) c1508trl c1508trr (by decide +kernel) c1508trl_closed c1508trr_closed
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1102722) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 14105268687
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc7cc033f00313c03f000000c00f000cc0
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc0ce333bcce3cf7f3d30f7c3d0cf40f2
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 14111668687
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100fc7fcc00c3f03cfc0c303f0c0000003000fc0003cc0
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfc3cce3c0fc033f003c80cf23c0f4033d3ccf430ce
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 14121268687
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f03fbc3d03c8cfe00f40310fc7c000000c0033f0c3d
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14124468687
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f403d30f7c3d33f00310000c00f0003f1
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 14127668687
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc3d03c8cfe00f40310fc7c000000c0033f0c3d
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 14137268687
noncomputable def c1514tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cdf55d66b0b1781159ac7cde04566b0b17d5759ac000b55b6270b178000420000000004000028000408000a0436271f378000420
noncomputable def c1514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be68aaeaf62f98008abd9be60022af4058a2ababd00008aada540002eab6950000869ca040002da728100000021a540588008abd
noncomputable def c1514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1514tll c1514tlr
noncomputable def c1514trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c5f55d5738002d5755c62c5e0455739f3781155ce00000434e08000556d3820162baaeaf62f9aeababd9be6baaeaf400281155c6
noncomputable def c1514trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f9aeab7d78be68aadf5e6f9a2ab7d78be6baadf5e2f980087d701620021edc058a2ab7b70162baadede6f980087d7
noncomputable def c1514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145291556302) c1514trl c1514trr
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678351116989) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaea0456ab6810d5d568aac0040000), (unpackWindows 7 3 5 0x137ce2f980b17cde58bc0028000), c1514t⟩
theorem c1514tll_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tll.values = true := by
  decide +kernel
theorem c1514tlr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tlr.values = true := by
  decide +kernel
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1514tll c1514tlr (by decide +kernel) c1514tll_closed c1514tlr_closed
theorem c1514trl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trl.values = true := by
  decide +kernel
theorem c1514trr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trr.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145291556302) c1514trl c1514trr (by decide +kernel) c1514trl_closed c1514trr_closed
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678351116989) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 14140468687
noncomputable def c1515tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd6f95eeab0b3bed7baac2cee0466ab2f5b8119aac2cef95eeab0002ed6f99c2ce20001080002810d99c000000004000028000408000b95be672f588000420
noncomputable def c1515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6d6f38200008cade5ab7a8008cc500000434e08000656f38200000021a540598008cc500000008a0400021a72810000b79ca0677a8008cc5
noncomputable def c1515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254492052140) c1515tll c1515tlr
noncomputable def c1515trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9dea8caf77ab7aa32bdde2cefb5ed75af5bed7b5d601668caf77af5b81195d62cef95ed758002ed7b5ce000a0465738002e57b5ce2cee046575af5be57b5d6
noncomputable def c1515trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x277aaf6bbefadeabdaefbeb7a80088e79dea8caefbeb7aa32bbef01668caeefc059af6bbbf9deabdaf77ab7aaf6bdde016600222de77a80088e7
noncomputable def c1515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24074698206) c1515trl c1515trr
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49723286) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36bde57b0233b5bf2b7810d5ed68cac0040000), (unpackWindows 7 3 5 0x17adcb3bd6f59dea02cc0028000), c1515t⟩
theorem c1515tll_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tll.values = true := by
  decide +kernel
theorem c1515tlr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tlr.values = true := by
  decide +kernel
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254492052140) c1515tll c1515tlr (by decide +kernel) c1515tll_closed c1515tlr_closed
theorem c1515trl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515trl.values = true := by
  decide +kernel
theorem c1515trr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515trr.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24074698206) c1515trl c1515trr (by decide +kernel) c1515trl_closed c1515trr_closed
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49723286) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 14143668687
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fc03ff3c0f400f20c3f8003100fc7f0000000030000c3f0003d
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 15369268687
noncomputable def c1517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4031f0c4cfc0000c00f000ffc
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff40fdc0f4c3df0f70fd
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1517tll c1517tlr
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcfcef3383ceff380ce3fcbff2f3cbffd03c8cf20fc8cce
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tll.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tlr.values = true := by
  decide +kernel
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 15375668687
noncomputable def c1518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c43f100c703130c7cfc3ff3c000000c0033f3ffc
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff4c3df0f403d3fc7ff1c0f4cfd
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1518tll c1518tlr
noncomputable def c1518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383ce033b0ce333b3f23fcbcf2c3c8cf20fcbff2
noncomputable def c1518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffff0fff3fc3ffc0ffc3f3f3bfce00fc0ff
noncomputable def c1518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1518trl c1518trr
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1518t⟩
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tll.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tlr.values = true := by
  decide +kernel
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518trl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518trl.values = true := by
  decide +kernel
theorem c1518trr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518trr.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1518trl c1518trr (by decide +kernel) c1518trl_closed c1518trr_closed
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 15401268687
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe03c8c3df0f40fe0fc4031f0c7c000000c0033f003d
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 15404468687
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f43f100f4c3d33f00310000c00f003c31
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0ffcfe0ff8ffef0f80fef0c80f230f8cfe
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 15407668687
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef0f40f233f803df0c43f133f00003003c0000c4c3d
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 15414068687
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03100fc4f3fcfcff000310c3f003fc000003000fc00033fc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcf03f0c3fcf0ff0c3f8f0fe3c0f7f03d003cbf0fe
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 15417268687
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff4c3d0fc403df0f4ffc00c7c000000c0033f3c31
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3f83f2fff40f203f83fe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 15420468687
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7cfd0fc403d30f4ffc00c7c000000c0033f3c31
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe03c83f203f83fe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 16646068687
noncomputable def c1525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc000c430fccc3f0f0fcc03f0c0fc000003000003f3c0fc
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f4f3f1fcfc4003df0fc433f100fc703f130fc733f1
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1525tll c1525tlr
noncomputable def c1525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3b00f2303cbc0f23c0cbf032cc3f4f0fdfc3f400f2
noncomputable def c1525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc303fcc0fcf03fccf38f3ce30f3bc3ce0cf3bf3ce
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1525t⟩
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tll.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlr.values = true := by
  decide +kernel
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trl.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trr.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 16649268687
noncomputable def c1526tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4031c0c43f1f3f0ffc0000c0033f3ffc
noncomputable def c1526tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdffc403dc0f70fd
noncomputable def c1526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1526tll c1526tlr
noncomputable def c1526trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f2fff7c3203c8cf2
noncomputable def c1526trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff3bc3ff3ff3cef03bcce0f38fce
noncomputable def c1526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1526trl c1526trr
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526tll_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tll.values = true := by
  decide +kernel
theorem c1526tlr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tlr.values = true := by
  decide +kernel
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1526tll c1526tlr (by decide +kernel) c1526tll_closed c1526tlr_closed
theorem c1526trl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526trl.values = true := by
  decide +kernel
theorem c1526trr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526trr.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1526trl c1526trr (by decide +kernel) c1526trl_closed c1526trr_closed
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16665268687
noncomputable def c1527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f0ffc00c4cc00000c003c00fc0
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f433d00f4c3df0f4f3d
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1527tll c1527tlr
noncomputable def c1527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xceffcbc0efc380f2fff7c32fccbcf2
noncomputable def c1527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffcef3383ce3f3bc3f
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tll.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tlr.values = true := by
  decide +kernel
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trl.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trr.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 16671668687
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4003100fc433fc0000030000c3f03ffc
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc800f2fc3c8fffd3c3f4f3fd03ff7f032
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1528tll c1528tlr
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc0f3f3c0fcf33f3fcfc3fce0cf3bf3cefc0380ff20ffcbfff2fc33bffce
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 16678068687
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffe03cbcfdf0c83fe00f40310fc4cfc0000c00f3f0cfd
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 16681268687
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3203c8ffe33f43f100f4cfc0000c0000c7cfd
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 16684468687
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40310000c0033f03f1
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbcfe03cbc3e33f83fe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 16694068687
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00cfcf3f0cc00000c003c003c0
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f433d33f43f1fff00310cc403d
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfeffcbc3efcf80f2fff7c32fccbcf2
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3ffbffef0fccff
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 16697268687
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff403d33f7cfd3ff00310000c0033f03f1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3ff0fbcfef0c80f20fc83fe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 16700468687
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c803d33f7cfd3ff00310000c0033f03f1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 16703668687
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fc0ffffc0c800f20cff803f1000f430fc000003000000c4f0fd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 18114868687
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0ff0320fc403d03c803133c7c3c0000c0033f3cf1
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 20482868687
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03d03c80310000c0033f03f1
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 21766068687
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40310fc403d33f03fc0000c0003f0ffc
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0f38c3f3ff40f20fcbc3f
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 21769268687
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f100f4ffc0000c0033f0031
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f20ff4ffd03c83ce
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 21775668687
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03fccfd03c83ce00c43f10000c0033f003d
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 21782068687
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc00c4f000000c000c00cfc
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc3ce33f4ffd03cbc3f
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 21785268687
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc00c43313300fc00000c003c00cfc
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc0f20cf4cfd3ff43ce
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 21798068687
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfd03c83fe00c43f10000c0033f003d
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 21801268687
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfd03c83fe00c43f10000c0033f003d
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 21804468687
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40310000c0033f03f1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbcfe03cbc3e33f83fe
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 21807668687
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc403d33f4ffc0000c0033f0031
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f03c83f20ff8cff
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 21814068687
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4cfc3ff003133003c00000c003c00fc0
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff3ff40f200f433d33f43fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 21817268687
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0ff8ffd03cbc3f00f40310fc4cfc0000c003ff0cfd
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 21820468687
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd03c83fe00f40310fc4cfc0000c003ff0cfd
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 23049268687
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403dc0f70fd3ff00310000c0033f03f1
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3f3bc3ff3fcff203c8cf20fc8cce
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 23055668687
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803d0ff40f23ff00310000c0033f03f1
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f3fc8cce3f3bc3f
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23065268687
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0cf40f233380310fc4f000000c0033f003d
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 23071668687
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfff3f03c8ccef0fc0310fc4f000000c0033f003d
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 23081268687
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3d03c8cfe00c43f10000c0033f003d
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 23084468687
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40310000c0033f03f1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbcfe03cbc3e33f83fe
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 23087668687
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00f40f233f80310000c0033f03f1
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 23094068687
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc43f10ff0ffc00c43c03f00f000000c003300cfc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0ff8ffe0cf40f233fbc3f
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 23097268687
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f80f20fc8ffe00f40310fc4cfc0000c003ff03fd
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 23100468687
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff83f233f8ffe00f40310fc4cfc0000c003ff00f2
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 23103668687
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3ff83f233fbc3f00f40310fc4cfc0000c003ff00f2
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 24386868687
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3ff00310fc4cfc0000c0003f03fc
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 24450868687
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc403d03f4ffc0000c0033f0031
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83c3f0ffcff
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 24706868687
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3ff00310fc4f000000c000c00cfc
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 24770868687
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc00c43313300fc00000c003c00cfc
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f0cf40f20f0ccff
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 25026868687
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff00f40310fc4cfc0000c003ff00f2
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 25346868687
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc4cfc3ff003133003c00000c003c00fc0
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f0cf40f20fcccff
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 25410868687
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff00f40310fc4cfc0000c003ff00f2
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 25474868687
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc0f20fc403d3ff00003000cfc00c43f2
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 5314868787
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c03203c800f0fc403103c4c3c0000c0033f003d
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 5954868787
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0fc8c3203c803300f40310fc4cfc0000c003ff00fd
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 18114868787
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfff3ffc03c0c80f2f0fc3f133c7cf133f00003003c3c00c403d
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 18306868787
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfff3ffc3ff00cc3f03fc03d00c43f1f0f00003000c3c33f00f2
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 18946868787
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff00f40310fc4cfc0000c00f3f00f2
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 67188447
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c300f40f203300003000031
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 73588467
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200380310000c00033003d
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 79988467
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c800e000c0310000c00033003d
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 102388467
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200f80310000c00033003d
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 105588467
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330f40f200f803130c7c000000c00033003d
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 2627188487
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f20f0c0310000c00033003d
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 3907188487
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c00f03c8003030c03100f400c0000c000330032
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 14147188487
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033003d
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 70388627
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c300f4c3d03c8c3c03f3c000000c0000f0031
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 73588627
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0c03d30f40f230f00fc0000c00f000031
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 76788627
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303380c303c8c3d00c800e00c4c3c03f3c000000c0000f003d
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 86388627
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3f00f3003000000c00f000f00
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f20338c3d03f003100f4f3d
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 89588627
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf40f20338c3d00c433100f433d
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 92788627
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf3cc000f0c3c3c03f000000c00f000cc0
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203380c30cf4f3d00c403d30f4332
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 95988627
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f2033830330f433d00c433100f4f3d
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 102388627
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c03d30f40f230f00fc0000c00f000031
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 105588627
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c03d30f40f230f00fc0000c00f000031
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 118388627
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f3f3c03f3c3cff00c3c3cf03c03303cc03c000003003c00fc00fc0
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfef3f80f23cf7f3d03fbc3d00f4c3d00c43fc3ff3ffc0cc433d
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 121588627
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc403dfff03fc3ff003133f3c3c03f3c000000c0030f3cfc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0c3fe33fbcfe3ff80f20fc8ffdf0f43fdfff40fe
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 124788627
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f3c000000c0030f0cfc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffe0fc80fe30f7c3d03c8cfe
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 127988627
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c03d30f40f230f00fc0000c00f000031
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 70388647
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c300f4c3d03c80fc00c7c000000c0000f0c31
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 73588647
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203380310000c0003f003d
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 76788647
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303380c303c8c3d00c800e30c40fc00c7c000000c0000f003d
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 86388647
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c330f4f3d03c80fc00c43000000c003c0003d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 89588647
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c33cf4c3d0cf40f20cc40fc00c4f000000c00330003d
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 92788647
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf30003cf0f0f000000c00f003f00
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3133c7c3103f003130c4f31
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0cc80f2003bf3d30f7c3d3cf4032
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcce030c0ce0c38f0efc38cce
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 95988647
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0c0cf3d30f433d03c833103f003103000003000f00330003d
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 102388647
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfef3f80f230f7c3d03fbc3103f003130f00003003c00f0f003d
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 105588647
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80310000c0003f003d
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 118388647
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc40fc0ff003133003c00000c003c00fc0
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c80fe0ff8cfd30f433d3cf4ffd
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 121588647
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40310fc403d33f03fc0000c0003f0ffc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c0fe33f83fefff40f2f3f43fd3ff43f2
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 124788647
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c30fc8ffd03c80fe30f403100f40fc0000c000ff0cfd
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 127988647
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80310000c0003f003d
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 89588667
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230380310000c0003f003d
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 105588667
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfe30fbc3d03c80fe00f4031f0c7c000000c0003f0c3d
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 118388667
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230f80310000c0003f003d
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 121588667
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c330f80f20fc8cfe03f403100f40fc0000c000ff03fd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 124788667
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c333f8c3e03f83fe03c803100f40fc0000c000ff03f2
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 2627188687
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f403dc0f70fd00c43fccff00fc0000c00c3f3031
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf3f0cc0f0f3cff20f0c3f2c3c8cf2cfcb3c3
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 5187188687
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c803dc0f40f2c3f00310000c0003f3031
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cc0f033c3cfcf0cfc3000f0030f0c00f
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 9027188687
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f20f0c0310000c0003f003d
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 11587188687
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0030f0c00f00c403d0000c0003f00f2
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 20547188687
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20f0c0310000c0003f003d
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 21827188687
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f0c0f20fc8c3f03f403100f40fc0000c000ff03fd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 24387188687
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c83c330fc0310000c0003f003d
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 198388447
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203380310000c00003003d
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 198388487
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c300380ce000c03d00c800c0000c0000c40f2
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 198388627
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203380310000c0000f003d
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 198388647
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0c03d30f40f200f00310000c00f000c31
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 201588407
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80ce00c4000300003d
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 1487988407
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce0f0c03d0000c0000c40f2
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 2767988407
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce0f0c03d0000c0000c40f2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 14287988407
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0f0c03d0000c0000c40f2
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 15567988407
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c300fcc3d03c80ce00c4c310000c00f00003d
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 230388427
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c300f4c3d03c8c0c00c4c000003000f000c31
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 230388487
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c8003dc00f70032cc03000310000030000c0330031
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c03c3c0f0cc3c3303f8c003c00f800fec03f8c0c3
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 230388627
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3d03c80fe30f00310000c00f00003d
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 230388647
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfe03c8c3df0f40fef0c7c3c00c7c000000c0030f003d
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 233588407
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803d0000c0000c4c3d
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 21996788407
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffdf0c80f200f43fd0000c0000c4ffd
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe0f0ccfff3f83fef0f80fe33f8ffe
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 1519988407
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30f40f203f803130c4c000003000f00003d
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 2799988407
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f203c83fdcff70f203f403dc0f40310000c00c0c70fd
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf3f0cc0f0f3f3fe0f0f0fe3fc80fe0ffb3c3
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 14319988407
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f83c300c403d0000c00f000c3d
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 15599988407
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f0cc3f33f80f203fbcfe30f7c3100f7c000000c0000c7c3d
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 21999988407
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f0c0fe0ff8c3f03c80fd0ff40310000c0000f43f2
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 249588627
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dfff00310fc4cfcf3f3c000000c00f0f0ffc
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c3f3f83fe3ff83f203fbffd0ff4ffd03c8cfe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 249588647
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc403df0f4ffc0000c0033f0031
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fefff40f20fc8cfe
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 249588667
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fefff80fe03cbc3ef3f8cfd0fc403d3ff00003000cfc00c4ffd
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 1539188447
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c00003003d
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 1539188467
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0f2030c3c300c403d0000c000030032
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 1539188627
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c0000f003d
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 1539188667
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20f0c0310000c0000f003d
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 1539188687
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2303c8003dc00f400f2c00f00031000003000000f30031
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c33c30033f00cf00f0f03c3c000cc0030c00cc3c3
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 2819188407
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c83c300c4000300003d
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 4102388407
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e0f0c03d0000c0000c40f2
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 4105588407
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e0f0c03d0000c0000c40f2
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 4134388407
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c03d0000c0000c40f2
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 4137588407
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0cf03c803e03f8c3100f7c000000c0000c4c3d
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 14339188447
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c403dc0f4ccc0000c003030031
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc333c83c3cf0c0ff
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 14339188487
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c803dc0f40f233300310000c003033031
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf0cfc3000f0030f0f03f
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 14339188667
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03c83c303fc03100f4c3c0000c00f0f3c32
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 14339188687
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2f03c8003dc00f400f2cc0f000310000030000c0f30031
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fcf3c3003ff00ff00f0f03c3c000fc0033c00fc3c3
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 15625588407
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80ce0f0c03d0000c0000c4c3d
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 15628788407
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f03380f200380c330f4c3100f7c000000c0000c4032
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 15631988407
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03c80ce0f0cc3100f7c000000c0000c4c3d
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 15638388407
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff3cf40f2033803100f43000000c003c00c3d
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 15641588407
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff03c833d3cf40ce00f40310cc4f000000c003300c3d
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 15647988407
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030c0ce0c0c3c330f4c3100f7c000000c0000c40f2
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 15657588407
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0c03d0000c0000c4c3d
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 15660788407
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc3df0c803d0000c0000c4c3d
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffcfef0f80fe33f83c3
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 15663988407
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ff0ffcfe03f8cfe0f0fc3d00f4c3d00c40003003c00f0c40f2
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 15670388407
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40310cc403d33003c00000c003c00fc0
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff83c303fc0f23cf4cfd3ff40fe
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 15676788407
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ff83f203f83c33ff4c3d33f40310000c0000f40f2
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 15679988407
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0c03d0000c0000c4c3d
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 16905588407
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0f40f2c3cb0310000c0000c403d
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc333383c3cf0c0ff
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 16937588407
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3f83c303f80f230f8cfe30f7c3100f7c000000c0000c7c3d
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
