import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c1904M : Machine 4 := unpackMachine4 14120615297
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2705e5b96c03da796e5b0170580796c09c1601e5b01705e5b96c0000196d46000038009b3c0000000060170580001803da60000600003b6a9b3c
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca067058f2d8645c16dcb6192705b72d8645c16000e19270580038643da6dcb615000380796d8000f96e5b617058f2d864
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059128006740) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b0003ccd01ecdcb7336d380f2dcad82e0dcb72b6d38372dcad0000dcb6a760b80003cad01de0001234077e5b548d00003cb6a760b80f2dcad
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb4e196e56de0b800795b7b4e001e56de0b865b95b782e0000163c07b00009a700015194e080038003796000eda8de5807b65b59a7
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57291393) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7201e72dab72d1e5ada8c0018000), (unpackWindows 8 3 5 0x1ec7b4ed3841709c16b82c0038000), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059128006740) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57291393) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 1320615397
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830f0fcbcfdfff4cfe0fc4fcc03c43f000c00f03333c3d
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 2600615397
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fc8cfe03c40303333c3d
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 3880615397
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3f230f8cfe03c7c3d00c0cccf0c40f2
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 7720615397
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f233fbc3d00c0ccc03c7f3d
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 9000615397
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1f3c7ff100c7c3100c0ccc3f33f31
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8cfe3ff83f2f3f7ffd03c8c3e
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 10280615397
noncomputable def c1910tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1e13536936950784d0003da741e135a4d36950784d3d34da541e13534d36950784d3da4da541e135a3d36950784d3cf4da541e13533d36950784d0004da540000000000c00000700025a441e13403d36950784d0134da54
noncomputable def c1910tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d10000090d84d7400003c561355000005010001cf68f69d000074da3da740000000031404784d3d33da741e13534cf69d0784d68f3da741e134f3cf69d0784d4cf3da741e13404cf69d0784d6933da74
noncomputable def c1910tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132272123796084) c1910tllll c1910tlllr
noncomputable def c1910tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2135d00f4cf2d84d74f3d33cb6135d4da3cf2d84d75a4cf3cb6135d3da3cf2d84d7400133cb6135d0133cf2d84d74f4cf3cb6135d4cf3cf2d84d7403cf3cb6135d3cf3cf2d84d75a3cf3cb6135d4d33cf2d
noncomputable def c1910tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213554cf3d33d84d55a3cf4cf6135500f3d33d84d5400004cf613550003d33d84d54f3cf4cf6135d6934cf2d84d74f6933cb6135d3d34cf2d84d75a3d33cb6135d0134cf2d84d7534d33cb6135d4da4cf2d
noncomputable def c1910tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584241397419821) c1910tllrl c1910tllrr
noncomputable def c1910tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584240106557229) c1910tlll c1910tllr
noncomputable def c1910tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213553d34d33d84d5534d34cf6135568f4d33d84d54f3d34cf613554cf4d33d84d5404d34cf613554da3d33d84d5400134cf613556933d33d84d54f4cf4cf613554d33d33d84d54f68f4cf6135500f4d33d
noncomputable def c1910tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213550003d34d84d5403cf4d3613556936933d84d54f4da4cf613554d36933d84d5400004d3613554cf6933d84d55a3da4cf6135500f6933d84d54f6934cf613554da4d33d84d54f3da4cf613550136933d
noncomputable def c1910tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207511638845) c1910tlrll c1910tlrlr
noncomputable def c1910tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213554cf4d34d84d55a3d34d36135500f4d34d84d55368f4d3613550004d34d84d54f3d34d3613554d33d34d84d55a4cf4d3613550133d34d84d5533cf4d36135568f3d34d84d54f4cf4d3613553da3d34d
noncomputable def c1910tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213554d36934d84d55a4da4d3613550136934d84d5533da4d36135568f6934d84d54f4da4d3613554da4d34d84d5403da4d3613556934d34d84d54f4d34d3613554d34d34d84d54f6934d3613553cf6934d
noncomputable def c1910tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584205766808397) c1910tlrrl c1910tlrrr
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584206769181517) c1910tlrl c1910tlrr
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584205766742845) c1910tll c1910tlr
noncomputable def c1910trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x84d5404cf2da613553d33cb6984d5533cf2da6135500f3cb6984d54f3cf2da6135568f3cb690075da4da7d8401d73d369f610075d34da7d8401d768f69f610075cf3da7d8401d74cf69f610075c04da7d8613550003cb69
noncomputable def c1910trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213556934cb6984d54f6932da613553d34cb6984d55a3d32da613550134cb6984d5534d32da6135500f4cb6984d54f3d32da613554da3cb6984d55a4cf2da613553da3cb6984d5400132da613554cf4cb69
noncomputable def c1910trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207041809257) c1910trlll c1910trllr
noncomputable def c1910trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x70000d1161e13400005498000025a6070200775a4da3df400000031470200000f6981c0801dd01368f7d00774f4da3df401dd4cf68f7d0077403da3df401dd3cf68f7d00775a3da3df401dd4d368f7d
noncomputable def c1910trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x784d0004d53e1e13403d354f8784d3da3d53e1e13534cf54f8784d6933d53e1e135368f54f8784d68f3d53e1e13404cf54f8784d3cf3d53e1e134000f54f8784d00f3d53e1e13533cf54f8784d3d33d53e
noncomputable def c1910trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132272107820350) c1910trlrl c1910trlrr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207049214825) c1910trll c1910trlr
noncomputable def c1910trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x784d68f6953e1e13404da54f8784d3cf6953e1e135369354f8784d00f6953e1e13533da54f8784d4d34d53e1e135a4d354f8784d0134d53e1e13533d354f8784d68f4d53e1e134f4d354f8784d3da4d53e
noncomputable def c1910trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x73da7dd5e0001d369f7578784d4d32dd561e13404cb7558784d3d32dd561e135a4cb7558784d3cf2dd561e13533cb7558784d00015d561e13534da54f8784d6936953e1e13403cb7558784d68f2dd56
noncomputable def c1910trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132273134802238) c1910trrll c1910trrlr
noncomputable def c1910trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1e13d33cd6a0078534cf35a801e168f3cd6a00784f3cf35a801e14cf3cd6a0078404cf35a801e100024d6a00784000f35a800074cf6a1620001c03da858800073cf6a1620001da3da858801e100f3cd6a
noncomputable def c1910trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1e14d36983700785a4da60dc01e10136983700784f3da60dc01e14cf6983700784f4da60dc00000096981f00001a3da607c00073da6178600784f68f35a801e14da3cd6a0001d36985e1801e100f69837
noncomputable def c1910trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2067644271978) c1910trrrl c1910trrrr
noncomputable def c1910trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30074642786) c1910trrl c1910trrr
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132273130493246) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2022945759073) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 34 3 6 0x6936934da3d36804da68f6933da3cf6803da0096936933da4da4d34d34cf4d30134da3d34cf4cf3d300f4c00134da3cf68f6933d34cf3d33c04cf68f3d33cf3cf3c03cf0003c00090000c0000), (unpackWindows 4 3 6 0x784784d0001c0000), c1910t⟩
theorem c1910tllll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tllll.values = true := by
  decide +kernel
theorem c1910tlllr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlllr.values = true := by
  decide +kernel
theorem c1910tlll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132272123796084) c1910tllll c1910tlllr (by decide +kernel) c1910tllll_closed c1910tlllr_closed
theorem c1910tllrl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tllrl.values = true := by
  decide +kernel
theorem c1910tllrr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tllrr.values = true := by
  decide +kernel
theorem c1910tllr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584241397419821) c1910tllrl c1910tllrr (by decide +kernel) c1910tllrl_closed c1910tllrr_closed
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584240106557229) c1910tlll c1910tllr (by decide +kernel) c1910tlll_closed c1910tllr_closed
theorem c1910tlrll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlrll.values = true := by
  decide +kernel
theorem c1910tlrlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlrlr.values = true := by
  decide +kernel
theorem c1910tlrl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207511638845) c1910tlrll c1910tlrlr (by decide +kernel) c1910tlrll_closed c1910tlrlr_closed
theorem c1910tlrrl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlrrl.values = true := by
  decide +kernel
theorem c1910tlrrr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlrrr.values = true := by
  decide +kernel
theorem c1910tlrr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584205766808397) c1910tlrrl c1910tlrrr (by decide +kernel) c1910tlrrl_closed c1910tlrrr_closed
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584206769181517) c1910tlrl c1910tlrr (by decide +kernel) c1910tlrl_closed c1910tlrr_closed
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584205766742845) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trlll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trlll.values = true := by
  decide +kernel
theorem c1910trllr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trllr.values = true := by
  decide +kernel
theorem c1910trll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207041809257) c1910trlll c1910trllr (by decide +kernel) c1910trlll_closed c1910trllr_closed
theorem c1910trlrl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trlrl.values = true := by
  decide +kernel
theorem c1910trlrr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trlrr.values = true := by
  decide +kernel
theorem c1910trlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132272107820350) c1910trlrl c1910trlrr (by decide +kernel) c1910trlrl_closed c1910trlrr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207049214825) c1910trll c1910trlr (by decide +kernel) c1910trll_closed c1910trlr_closed
theorem c1910trrll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trrll.values = true := by
  decide +kernel
theorem c1910trrlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trrlr.values = true := by
  decide +kernel
theorem c1910trrl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132273134802238) c1910trrll c1910trrlr (by decide +kernel) c1910trrll_closed c1910trrlr_closed
theorem c1910trrrl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trrrl.values = true := by
  decide +kernel
theorem c1910trrrr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trrrr.values = true := by
  decide +kernel
theorem c1910trrr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2067644271978) c1910trrrl c1910trrrr (by decide +kernel) c1910trrrl_closed c1910trrrr_closed
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30074642786) c1910trrl c1910trrr (by decide +kernel) c1910trrl_closed c1910trrr_closed
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132273130493246) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2022945759073) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 14120615397
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccfe3ffbffdf3f43fd0fc83f13f300f13fc003033c03f03333c3d
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 16680615397
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33f83f2f0fbcfe33c80f1f0f7ccc00c0cccf0c7cf2
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 20520615397
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff833f0fcbcfdfff4cfef0f40f10fc4ccc00c00f03f33f3d
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 21800615397
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f233fbc3d00c0ccc03c7f3d
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 23080615397
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c3100c0ccc3f33f31
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff83f2f3f7ffd03c8c3e
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 2600615597
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffefff7cfd0ff43f2f0f40f10fc4cfc00c03f03ff00fd
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 7720615597
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c3f2f3f7ffd33f80f1f0f4cfc00c03303ff3f3d
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 9000615597
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1f3c7ff1f0c433100c0cfc3ff3f31
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff83f2f3f7ffd03c8c3e
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 14120615597
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 16680615597
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 20520615597
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffc3f2f3f7ffd33f80f10fc4cfc00c03f03ff3c3d
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 21800615597
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83fffff43f233f83f1f0f4ffc00c0cfc03c7cfd
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 23080615597
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fffffd0fc8cfe03c7c3d00c0cfc3ff3cfd
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 1320639257
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c7c3d03cbc3100c300c00c40f1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333cc3ecfc8ff2ffc8cfe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 5224639217
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000ccfef3fb00f3fc83f2cfcb0f100c00f1f0f7ff2
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 5544639217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfeffc8cfecfcbcfd0fc8ff2f0f4cf1f3c40f100c3030c3c4cfd
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03fffecff8ffe000f0cf
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 6184639217
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c00f0c3c30f1
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8ffdf0f4cfdf3f7ffd
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1927tll c1927tlr
noncomputable def c1927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cf3fe33fbcfe0ff8ffe
noncomputable def c1927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927trl.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927trr.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 7720639237
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33fbffd0fc8ffef0f40f10fc43f000c00f00c33cfd
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 7720639257
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cfe03c40300c33c3d
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 7720639277
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f230f8cfe03c7c3d00c030cf0c40f2
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 7720639337
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f233fbc3d00c030c03c7f3d
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 7720639357
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f3100c030c00c40f1
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33f8ffe333cc3efff40f20fc8f3e
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 7720639377
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f313c33f0c00c03300c30c31
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3f7ffd00c8f3dffc4c3df0f7f3d
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e00f8c3ef0f83f23ccbf32f3cbff2
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe33fbcfe3ff80cf
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 7720639457
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3fc7c3dfcf40f100c03300cf0cf1
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff8ccf0f3ccfe3ff7ffd0fc83fe
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 7720639477
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3f8ccff0fbcf20fc8cfef0f7c3103c4f3c00c033cfcf0cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 7720639537
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33fbffd0fc8ffefcf43f1f0f433c00c00f003c7cfd
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 7720639557
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f233fbc3d00c033c03c7f3d
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 7720639577
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7f3100c033cf0c40f1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33f8ffe333cc3efff40f20fc8f3e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 9384639217
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f233f80c3f0f433d00c033003c7f3d
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 10024639217
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf33fbffd0fc8ffefcf7c3d0cf40f100c03f00fc7cfd
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 11944639217
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33f80030c3ff3d00c00f1f0f43f2
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 12584639217
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3ff83f233f8033f3f7c3dfcf40f100c00f00fc7ffd
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 14120639257
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f83f2f0fbcfe33c80f1f0f703100c3c0cf0c7cf2
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 14120639337
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f43f233fbc0c00c000c30300f1
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 14120639437
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fc8cfef3fccfd03c7c3d33f0030f0c3c3cf3f3cfd
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 14120639537
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fc3f2f0f7cfdfff4cfe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 18024639217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f43f233c7cf100c303003c7c3d
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffef00ccff
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 18664639217
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff0fc8cfdf3f40f100c3c30f0f4cfe
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 20520639237
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f43f233f83cc00c000c03300f1
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 20520639277
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfd03c43f100c03f00f30c3d
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3fe0fc80fe33f8ffe
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 20520639297
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff83f233f80fff3f43f1f0f43cc00c03f003c7ffd
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 20520639337
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfefff43f23ffbc3dfcf43cc00c033003c7cfd
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 20520639357
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3d0cc7f3100c03ccf0c40f1
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33f8ffe33fcc3efff40f20fc8f3e
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 20520639377
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4fcc00c03f00f33fcc
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7cfd3ff7c3d0fc4ff1ffc4cfd
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcfbc3e33c83f23fc833e
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0ff8ffefffbcff
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 20520639437
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fc8cfe33f7cfdfff4ffe
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 20520639457
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffccfefff43f23ffbcfdf0f4cfd03c40300fc03fc0fc4ffd
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 20520639477
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8cfe03c40300ff3c3d
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 20520639497
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8cfe03c40300ff3c3d
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 20520639537
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfefff43f23ff83f1f0f43fc00c03f003c7cfd
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 20520639557
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cfe3ffbc3df3f40f100c03fc0fc7ffd
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 20520639577
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f233f8ffef0f7cfd00c03fc03c7ffd
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 22184639217
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff83f233f83c30ff7f3df3f40f100c0330f0f7ffd
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 22824639217
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff83f233f83f30ff7c3df3f40f100c03f00fc7ffd
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 24744639217
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0ccfe3ff8cfffff7f3df3f40f100c0330f0f43f2
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 25384639217
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cfffff7c3df3f40f100c03f00fc43f2
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 1326887237
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c3030c030cf1
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333f3fe33fbcfe0ff8ffe
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 1390887257
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c40f2c3c80f1c3c700c00c303000c4cf1
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc03f03c3fecff8cfeffc8c3ef3f8ffe
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 1454887257
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cbcf103c8cf2c3c703103c700c00c303000c4cf1
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00cffefffbc0f0ff8cfef3f8c3e3fcbff2f0fb3fe
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 1518887257
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2f0cb03230c80f233c40f1c3c700c00c303000c7cf1
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc033ffbffef03fcfe0ff8c3e3fcbff233fb3fe
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 1582887257
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0f2f3c40f20fc80f1c3c700c00c303000c4cf1
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03000f003f03f3fe3ffbcfe30f8cfe0ffbffe
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 1710887257
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2f3c70f133c40f2c0c7c0c00c700c00c303030300f1
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccffffb3fe3ffbc03f3fbc3e33fbff2cfc8ff230f83fe
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 1838887257
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0f2f3c40f20fc80f1c3c700c00c303000c4cf1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc03f03c3fecff8cfe30fbc3ef3f8ffe
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 1902887257
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0f2f3c40f20fc80f1c3c700c00c303000c4cf1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff00cc0ff03f3fe3ffbcfe30f8cfe0ffbffe
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 2094887257
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f233c7cf1c3cbc3103c700c00c303000c70f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfeffc8c3ef3f8ffe
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 2158887257
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfeffc8c3ef3f8ffe
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 2222887257
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c40f2c3c80f1c3c700c00c303000c4cf1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfeffc8c3ef3f8ffe
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 2478887257
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c40f2c3c80f1c3c700c00c303000c4cf1
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfeffc8c3ef3f8ffe
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 2542887257
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c40f2c3c80f1c3c700c00c303000c4cf1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfeffc8c3ef3f8ffe
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1326887277
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbcf100c8c3203c70f100c3030c030cf1
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0ff3f83fe3fcbff233fb3fe
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1454887297
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3c83f2c3cbcf103c8cf2c3c703103c700c00c303000c4cf1
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00fffe000fc0fcffbcfe0ffbc3effc8c3e33f8ffe
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 1710887297
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c3030c030cf1
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003f03cccfcff8ffe33fbcfe0ffbffe
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 2094887297
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f3c43f2cfc80f1c3c700c00c303030c4cf1
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc0ff03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 2350887297
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc0300ccc3330f000c303003c000c
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe0ffb3fe3ff8cfecfc8ff2ffcbcfe
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf003fc0f033fccf
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 2414887297
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c3030c030cf1
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033f03cccfcff8ffe33fbcfe0ffbffe
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1326895337
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f133c7cf1f0c000c00c303030c300c
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fef3343f233f8ffe
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1326919337
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343f2c337cf10334ccdc3c700c03c4c3000c3030f0c0cf1
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00ffff800ff03c3fecff8cfe3fcbff2f3f8ffe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 1326935337
noncomputable def c1987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ccc0f30fcc3c3000c303030c0330
noncomputable def c1987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccc30f0cfc33c0c003300c303030c
noncomputable def c1987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c1987tll c1987tlr
noncomputable def c1987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20334ccdf334ff103c4cf1f3c7ff1
noncomputable def c1987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0f0ff8ffefffbf0f
noncomputable def c1987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1987trl c1987trr
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1987t⟩
theorem c1987tll_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tll.values = true := by
  decide +kernel
theorem c1987tlr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tlr.values = true := by
  decide +kernel
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c1987tll c1987tlr (by decide +kernel) c1987tll_closed c1987tlr_closed
theorem c1987trl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987trl.values = true := by
  decide +kernel
theorem c1987trr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987trr.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1987trl c1987trr (by decide +kernel) c1987trl_closed c1987trr_closed
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1326959337
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33cf00f00c3c30fe00fc80ff20cff803f1003c4f0f1003c00030f00c0f030f003030cd
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 1326975337
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c0cf0300f1f0c000c00c303030c300c
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffef03cccf33f83fe33f7cfd0fc8ffe
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 1326983337
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40f133c7cf1f0c300c00c303030c3c31
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0f33fbcfe33f7cfd0fc83fe
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 1326999337
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c40fdf0c300c00c303030c00f1
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cffe0fc8cfe0ffbffe
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 1327015337
noncomputable def c1992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0f30fcc30f0f0c033000c303030c3330
noncomputable def c1992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33f0cc3303cc0c3330cc030c0cf030f0c
noncomputable def c1992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1992tll c1992tlr
noncomputable def c1992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ff103f4cfdf3c43f1ff300f133c4ff1
noncomputable def c1992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffffbc0f33f83fe3ffbf0f
noncomputable def c1992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1992trl c1992trr
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1992t⟩
theorem c1992tll_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tll.values = true := by
  decide +kernel
theorem c1992tlr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tlr.values = true := by
  decide +kernel
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1992tll c1992tlr (by decide +kernel) c1992tll_closed c1992tlr_closed
theorem c1992trl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992trl.values = true := by
  decide +kernel
theorem c1992trr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992trr.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1992trl c1992trr (by decide +kernel) c1992trl_closed c1992trr_closed
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 1327023337
noncomputable def c1993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f30c3c3c3000c303030c3330
noncomputable def c1993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f1cc330cccf30cf1
noncomputable def c1993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1993tll c1993tlr
noncomputable def c1993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbffd0fc83fd03f4cfdf3f4ffd
noncomputable def c1993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f3ffbffef03cccf
noncomputable def c1993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1993trl c1993trr
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1993t⟩
theorem c1993tll_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tll.values = true := by
  decide +kernel
theorem c1993tlr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tlr.values = true := by
  decide +kernel
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1993tll c1993tlr (by decide +kernel) c1993tll_closed c1993tlr_closed
theorem c1993trl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trl.values = true := by
  decide +kernel
theorem c1993trr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trr.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1993trl c1993trr (by decide +kernel) c1993trl_closed c1993trr_closed
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 1327031337
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4cf1f3c7c3000c303030c300c
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc0f333c3fef3f43f233f8ffe
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 1327039337
noncomputable def c1995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f000cc3c3303ccc3cc30000c3c0303c0c0fc30
noncomputable def c1995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40cccf333000ccf0033cc0cf0c33c0cc
noncomputable def c1995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c1995tll c1995tlr
noncomputable def c1995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f803f20c3f830fd033c4fcf13cfc43cfd
noncomputable def c1995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3cfccf00f3cf30f0fff8f00f3f03cf0cf
noncomputable def c1995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1995trl c1995trr
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1995t⟩
theorem c1995tll_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tll.values = true := by
  decide +kernel
theorem c1995tlr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tlr.values = true := by
  decide +kernel
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c1995tll c1995tlr (by decide +kernel) c1995tll_closed c1995tlr_closed
theorem c1995trl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trl.values = true := by
  decide +kernel
theorem c1995trr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trr.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1995trl c1995trr (by decide +kernel) c1995trl_closed c1995trr_closed
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 1326887357
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c4cf1f3c4c3100c3030c033c31
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cffe33fbcfe0ffbffe
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 1326887377
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cffe33f83fefffbc32f3c4c3203c4030c0c300c33c43f2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 1454887397
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf133cbcf2c0c40f100c3030c030cf1
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333fffe33f83fe3ff8c03
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 1710887397
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f233f80f133c7cf1c030c0c00c30300033c0c
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf300fc033ffbffe000c00f
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 2094887397
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe33c7cf10fcbc3100c3030c0300f1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cc330ff8ffefffbc33
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 2350887397
noncomputable def c2001tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c2001tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff133c7cf10fc73ccc330cccf3300f1
noncomputable def c2001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2001tll c2001tlr
noncomputable def c2001trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cfc330cccffe0fc8cfe0ffbffe
noncomputable def c2001trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2001trl c2001trr
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2001t⟩
theorem c2001tll_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tll.values = true := by
  decide +kernel
theorem c2001tlr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tlr.values = true := by
  decide +kernel
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2001tll c2001tlr (by decide +kernel) c2001tll_closed c2001tlr_closed
theorem c2001trl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001trl.values = true := by
  decide +kernel
theorem c2001trr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001trr.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2001trl c2001trr (by decide +kernel) c2001trl_closed c2001trr_closed
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 1326895437
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343f233c7cf1033703c03c4c3000c303000f30f1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0ff3f83fe3fcbff233fb3fe
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 1326919437
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f3c40cdc3340f1c3c4c3000c3030c0f0cf1
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe003fc0f0ffb3feffc8cfef3f8ffe
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
