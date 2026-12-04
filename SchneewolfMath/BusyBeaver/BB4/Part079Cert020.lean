import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1163M : Machine 4 := unpackMachine4 14136655287
noncomputable def c1163tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4a80001080076810f9446ae800010828ba00004206ca80001081b268000420a49a0001081ab68000420000000004000768000408a2da000108007a0000420
noncomputable def c1163tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ab6be2f944a2daf8be511b2a010f944a4a8043e510076be2f94401e8043e511aba010f944a2da043e511b26810f944a49a043e5128ba010f944
noncomputable def c1163tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835696978244) c1163tllll c1163tlllr
noncomputable def c1163tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38008a353b5600228d40000002281000087c4a0400045f1281a2e8f8be511b2a3e2f944a49af8be51007a3e2f9446ae8f8be51292a3e2f944
noncomputable def c1163tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25490008a35000e87c68d64d90008a353d2400228d57490008a35951600228d4ed90008a35935600228d4f458008a355d1600228d56d90008a35
noncomputable def c1163tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569139493429) c1163tllrl c1163tllrr
noncomputable def c1163tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865825843524) c1163tlll c1163tllr
noncomputable def c1163tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x952487c68d4003c5f1a35936487c68d4f4921f1a355d2487c68d6545a1f1a353b6487c68d4f45a1f1a355b5687c68d64d5a1f1a355d1687c68d56d921f1a35
noncomputable def c1163tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x174945f1a35952517c68d56d945f1a35936517c68d4f4945f1a355d1717c68d6545c5f1a355b5717c68d64d5c5f1a353d1717c68d4ed945f1a35
noncomputable def c1163tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019456985653) c1163tlrll c1163tlrlr
noncomputable def c1163tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf4900087d15d240021f44ed900087d15b640021f464d900087d13d160021f4574580087d13b560021f456d580087d193560021f4654580087d1
noncomputable def c1163tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24d921f17d13d2487c5f46545a1f17d13b6487c5f456d921f17d1935687c5f44f45a1f17d1000e87c5f44ed5a1f17d15b5687c5f45745a1f17d1
noncomputable def c1163tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562216462289) c1163tlrrl c1163tlrrr
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939558865) c1163tlrl c1163tlrr
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019419236917) c1163tll c1163tlr
noncomputable def c1163trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x936517c5f44f4945f17d1951717c5f44ed945f17d15b6517c5f464d5c5f17d13d1717c5f44ed5c5f17d1952487c5f44003c5f17d15b5717c5f45745c5f17d1
noncomputable def c1163trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2926810f8ae01e8043e2b9ab6810f8aea2da043e2b9b26810f8ae0000043e2780003e2f89e952517c5f4400000453820000f894e08076810f8ae
noncomputable def c1163trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600217094097) c1163trlll c1163trllr
noncomputable def c1163trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1aba3e2f8aea2e8f8be2b9b26be2f8aea49af8be2b807a3e2f8ae01daf8be2b9ab6be2f8aea2e8043e2b9b2a010f8aea4a8043e2ba8b6be2f8ae
noncomputable def c1163trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b2a010f5caa4a8043d72807a010f5ca6ae8043d72a8ba010f5caa2da043d729b26810f5caa4a8f8be2b8076810f5ca6ada043d72a926810f5ca
noncomputable def c1163trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1866765367470) c1163trlrl c1163trlrr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1836636502190) c1163trll c1163trlr
noncomputable def c1163trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe87c5a5c003c5f16976ca8f8bd72a92a3e2f5ca000e0009a5c07a3e2f5ca6ae8f8bd729b26be2f5ca6adaf8bd72a8b6be2f5caa49af8bd72a8ba3e2f5ca
noncomputable def c1163trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x174900086bf95240021afd6d900086bf93640021afcf4900086bf5d160021afe54580086bf5b560021afe4d580086bf3d160021afced900086bf
noncomputable def c1163trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383678655) c1163trrll c1163trrlr
noncomputable def c1163trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x174921f16bf952487c5afd6d921f16bf936487c5afcf4921f16bf5d1687c5afe545a1f16bf5b5687c5afe4d5a1f16bf3d1687c5afced921f16bf
noncomputable def c1163trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x174945f16bf952517c5afd6d945f16bf936517c5afcf4945f16bf5d1717c5afe545c5f16bf5b5717c5afe4d5c5f16bf3d1717c5afced945f16bf
noncomputable def c1163trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019456984767) c1163trrrl c1163trrrr
noncomputable def c1163trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019419236031) c1163trrl c1163trrr
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31874807242) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600179345361) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c50f8be2f021e00200010000), (unpackWindows 24 3 5 0xa4a8d9528ba357401e92a497491e929364b6c8ed9524d6c9b45b5ab680ed9516ba2cf45c9ab5b5676ac0038000), c1163t⟩
theorem c1163tllll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllll.values = true := by
  decide +kernel
theorem c1163tlllr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlllr.values = true := by
  decide +kernel
theorem c1163tlll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835696978244) c1163tllll c1163tlllr (by decide +kernel) c1163tllll_closed c1163tlllr_closed
theorem c1163tllrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllrl.values = true := by
  decide +kernel
theorem c1163tllrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllrr.values = true := by
  decide +kernel
theorem c1163tllr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569139493429) c1163tllrl c1163tllrr (by decide +kernel) c1163tllrl_closed c1163tllrr_closed
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865825843524) c1163tlll c1163tllr (by decide +kernel) c1163tlll_closed c1163tllr_closed
theorem c1163tlrll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrll.values = true := by
  decide +kernel
theorem c1163tlrlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrlr.values = true := by
  decide +kernel
theorem c1163tlrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019456985653) c1163tlrll c1163tlrlr (by decide +kernel) c1163tlrll_closed c1163tlrlr_closed
theorem c1163tlrrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrrl.values = true := by
  decide +kernel
theorem c1163tlrrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrrr.values = true := by
  decide +kernel
theorem c1163tlrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562216462289) c1163tlrrl c1163tlrrr (by decide +kernel) c1163tlrrl_closed c1163tlrrr_closed
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939558865) c1163tlrl c1163tlrr (by decide +kernel) c1163tlrl_closed c1163tlrr_closed
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019419236917) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trlll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlll.values = true := by
  decide +kernel
theorem c1163trllr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trllr.values = true := by
  decide +kernel
theorem c1163trll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600217094097) c1163trlll c1163trllr (by decide +kernel) c1163trlll_closed c1163trllr_closed
theorem c1163trlrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlrl.values = true := by
  decide +kernel
theorem c1163trlrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlrr.values = true := by
  decide +kernel
theorem c1163trlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1866765367470) c1163trlrl c1163trlrr (by decide +kernel) c1163trlrl_closed c1163trlrr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1836636502190) c1163trll c1163trlr (by decide +kernel) c1163trll_closed c1163trlr_closed
theorem c1163trrll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrll.values = true := by
  decide +kernel
theorem c1163trrlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrlr.values = true := by
  decide +kernel
theorem c1163trrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383678655) c1163trrll c1163trrlr (by decide +kernel) c1163trrll_closed c1163trrlr_closed
theorem c1163trrrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrrl.values = true := by
  decide +kernel
theorem c1163trrrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrrr.values = true := by
  decide +kernel
theorem c1163trrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019456984767) c1163trrrl c1163trrrr (by decide +kernel) c1163trrrl_closed c1163trrrr_closed
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019419236031) c1163trrl c1163trrr (by decide +kernel) c1163trrl_closed c1163trrr_closed
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31874807242) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600179345361) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 14136655387
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff33c0ccf03fc0fc33f00c303c000003000cc03cc0
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f8c3f3cfcf0d03c83f130c4f3130343f2
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 14136655487
noncomputable def c1165tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e8043e6b293a00004206cda043e6b2936810f9aca4da000108007a00004200000000040007680004086cda0001081b3a0000420
noncomputable def c1165tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2281a4e8f5be6b0076810f9c401daf5be71007a3d6f9aca4e8043e6b1b36bd6f9aca4daf5be6b1b3a3d6f9ac
noncomputable def c1165tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870996240812) c1165tlll c1165tllr
noncomputable def c1165tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d2687ae8d4003a1eba353b6687ae8d66d9a1eba359b6600228d4f498008a350000b7c4a040038008a353b6600228d67498008a35
noncomputable def c1165tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf4980087d1000e0021f44ed980087d19b660021f44f49adeba35000eb7ae8d4ed9adeba359b66b7ae8d6749adeba35
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699825166901) c1165tlrl c1165tlrr
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35590785) c1165tll c1165tlr
noncomputable def c1165trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d26b7adf44ed9adeb7d19b66b7adf44f49adeb7d13d2687adf46749a1eb7d1000e87adf44ed9a1eb7d19b6687adf44003adeb7d1
noncomputable def c1165trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x293a010f5cea4da043d73807a010f5ce6ce8043d738076810f5ce0000f894e08000010f89e0000f5be279b36810f5ce
noncomputable def c1165trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1165trll c1165trlr
noncomputable def c1165trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b660021afc003a1f1697000eb7c5a5ced980086bf6ce8f5bd73a93a3d6f5ce6cdaf5bd73a936bd6f5ce01e8f5bd7380038002697
noncomputable def c1165trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2749adeb6bf3b66b7adafe6d9adeb6bf3d26b7adafcf49a1eb6bf9d260021afced9a1eb6bf9b6687adafe749a1eb6bf
noncomputable def c1165trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1050522191551) c1165trrl c1165trrr
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31874020814) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699789633489) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2df143e2f5bc087adeb43d600200010000), (unpackWindows 12 3 5 0xa4e8d9d007a4e933d2736cced9d26d6cda03b40038000), c1165t⟩
theorem c1165tlll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlll.values = true := by
  decide +kernel
theorem c1165tllr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tllr.values = true := by
  decide +kernel
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870996240812) c1165tlll c1165tllr (by decide +kernel) c1165tlll_closed c1165tllr_closed
theorem c1165tlrl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlrl.values = true := by
  decide +kernel
theorem c1165tlrr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlrr.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699825166901) c1165tlrl c1165tlrr (by decide +kernel) c1165tlrl_closed c1165tlrr_closed
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35590785) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trll.values = true := by
  decide +kernel
theorem c1165trlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trlr.values = true := by
  decide +kernel
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1165trll c1165trlr (by decide +kernel) c1165trll_closed c1165trlr_closed
theorem c1165trrl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trrl.values = true := by
  decide +kernel
theorem c1165trrr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trrr.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1050522191551) c1165trrl c1165trrr (by decide +kernel) c1165trrl_closed c1165trrr_closed
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31874020814) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699789633489) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 14136655587
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3f230340f203f8c31fff0031f0f0000c003c00f3f03f1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 14335055207
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f83c300c4c310003000f000c0d
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 14527055207
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff030c0f3033c00c033000003000f003f00
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f83c330fcf0d30c4f3130340f2
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 14591055207
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f83c330fcf0d0cc4f3130340f2
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 14655055207
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31cf03fc000c7f00c303c000003000cc03cc0
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccc30f0cfc30cf80fe3c3433203c80c3
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 14719055207
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3030f0cc3f03c80fe3cc4c0d3c34003
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 15167055207
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f033c0cc03f000003000f0030c0
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0fe0fccc3f3034f0d30c43313cc40f2
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 15359055207
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f83f300c4c310003000f000c0d
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 14168671207
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034330dcccc403310ccc4300d0c0c4fcc0000c4f00000000c0003c3033031
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0c0fccccecc00f303f30338ccf200338c0f2300c800f2033c80cce
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 14175071207
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc03c3000cc03330000c000000c0003c000c0c0
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc34300dcc03433310c0c7303100cc73331
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333800ce303380cf2300c800f2303c8ccf2
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccff303f0ccff3303cc00c03030cc0c303f
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 14466271227
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330fccf203cb0f2f3cbc0dc0c4c0dc030000f00000c00c7032
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 14466271327
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c303f003c80032300c8300300034c00c000c4f00000000300000030300d
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 14466271387
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c303f003c800030c00c00310c034000c00000f00030030c032
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 14466271527
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c0fc030d300c800f2300f0003100000f0000c300300d
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 14466271567
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330fccf203cb0f2f3cbc0dc0c4c0dc0f0000f00003c00c7032
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 14466271587
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300d0f034003100cf0c33c030c4f300300f0fc0000000f00000c00cc3c
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc3cc3cc30c0cc3cf30f3c03ccc0c00f2330c8c332cc00c30c3
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 14597471207
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330fc00e33cbcf2c0380f2f037032c0c4000f00003130370f2
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 14613471207
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c303f3003800f2000383003000c8000d0c034f000000003000000c4c032
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 14616671207
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331c0c4c31f0c7cc00003c00fc00031
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cc34f0dfc37c0d3cc7f31303430d
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec03830ecc3bcf203cb0f233c800e
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfcf03333bcce300ccc3
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 14645471207
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c0fcc032003c8c03e000c4300d00000f0000c300030d
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 14651871207
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330fc03e33cbcf2c0f80f2f037032c0c4000f00003130370f2
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 14655071207
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c303f0c30c033ecc00c0cc3003c8c03200cc8003100000f0000c034c03e
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 14872671207
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37c0d0c3730dc0c7c310003c0000c4c0d
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcce30ccc3f33cbcf2c0c80f2c3c8cce
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 14875871207
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1b8005ae101ee5ae2b2407bd6b8ac901ef8ae2b240000002281000000004000778000508d3520000a04003800ad3d
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15c4a478000625238200015c48e0807bd715ae101ee5ad6b8407bd6b5ae101ef8ad6b840000045382
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152522977) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e2b5c5e01e202d717800396b5c5e000f5ad717807d00b893600018ae2478fa68005c2601f40001aa800396b8946
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf8ae2f2c00396b8bcb000f5ae2f2c003d712bcb000e5c4a3a8fa68000483000e0009e5c07880b8bcb
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030839390) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90933534) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62b8ad705ae005c5715c56b5ad4b5a80b5ae2400140010000), (unpackWindows 5 3 5 0xfa01e27d340038000), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152522977) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030839390) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90933534) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 14879071207
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc3430d3037c0dcc34031c0c4cc00003c00f303c31
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccfcccef338cf203cb0f2f3c8c33
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 15106271227
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034031c0c40cc0003c0000330cc
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330fccf2c0c80f2c3cbcf2
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 15106271327
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333303f003fc00c0cc0cc00f30000000f0003f0000f00
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320c0340c0d0f034003130f300fcc33f300c31
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33cc0cf3c33ccccccf3200cc8c33203cc800f2
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0ffcf3ff30c0fc33f3cc3cc3cf3cf3cf33f3
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 15106271387
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d0cc3403313333000310c034fcc030330f0c000000f000033000ccc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fcccfc303f0cccf3333cc0fcccf2cc0ccc0f2300c800f2033c80333
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 15106271527
noncomputable def c1194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x186edefec43f9bb7bfb10186bdefec401fdb7f6ed000c037dbb43f9af7bfb1000c3dfdbb401fcf7f6ed30d88000da400000000400079800050801fc0026ed000c6dfdbb4
noncomputable def c1194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3cd8836f7f4c362006dfd3cd8edef7f4f362f7bdfd30d8edef7f4c3620dbdfd00003fb7a600001bede980079bfb75503f9a0dbfb10186801bec401e7bedd5430d8bdef7f4
noncomputable def c1194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104827649732) c1194tll c1194tlr
noncomputable def c1194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7f3fb76aa01fdbeddaa80005e85382000fdbabd34000004538201fc0001aa800026f4c1d0001dbd30740000002281000e04de9e0003bfb7a780001dbd0a04003800af4d
noncomputable def c1194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x61a0df637cfe6837d8df3f9af7f637c186edfd8df3f9bb7f637c003f6f4997061a002637cfe680004830030feddb4800c6fb76d2000e000a65c186bdfd8df
noncomputable def c1194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222501074) c1194trl c1194trr
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4181284993012) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1beedfd7bfa006f7dbbfb7026fdbd01b7edef7bde00240010000), (unpackWindows 6 3 5 0x7f00183f9a0c340038000), c1194t⟩
theorem c1194tll_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tll.values = true := by
  decide +kernel
theorem c1194tlr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tlr.values = true := by
  decide +kernel
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104827649732) c1194tll c1194tlr (by decide +kernel) c1194tll_closed c1194tlr_closed
theorem c1194trl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194trl.values = true := by
  decide +kernel
theorem c1194trr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194trr.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222501074) c1194trl c1194trr (by decide +kernel) c1194trl_closed c1194trr_closed
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4181284993012) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 15106271587
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c0f0c0fc3c3f00fc000000f0003cf00ffc0
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc37300d0fc340f3133ff0fffc000c4300d
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30cfcf33f303fcccff2003c80cf230fcb3033
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30ff0c0fc3f3f0c3fc33ff
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 15173471207
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337c0d03370310003c0000c4c0d
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330ffcf203cb0f233c800e
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 15189471207
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333343c0d303343c310c0c40c310c034f30000c00c30033000000030000f0003f0000031
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fcc3cc303fcf0cf00cecc0cf3333c0c3b000ec3038c332300c8cc32003c800ce
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 15192671207
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337c0d03370310003c0000c4c0d
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330ffcf203cb0f233c800e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 15253471207
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c43f003fc0000310cc00f30000000f0003f0000f00
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf230cc80f3233cc8cc32030343c0d300c80332
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33cc0cf3c33ccccc0fce3333803ce30f38cfce
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0ffcf3ff30c0fc33f3cc3cc3cf3cf3cf33f3
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 15256671207
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc37330dcccc4300dcc034003100cc4f0c000000f0003f3003331
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff333fcc0cc303fcc0fcc0ce033380cf2003c8c0f2333c8ccce
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15263071207
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20cc37330d300c800310c034f0c000000f0003f303300d
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff333fccccc303fcc0ff303300ccc0cce333c8c0ce333383333
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 15298271327
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0c033300c000c4000c0000030003c000c00c
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc303f003fc3033000c8c032003cb3033
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 15298271527
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x60d3cf3df441e034f3cf7d10060d0003df440183403cf7d10780d00f3df440006003df5cd000183cf7d734000000000080001d300000a081e06c0000749001e03cf7d734
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1cf7d75202035100f3cf7c60d44f3cf3df203513cf3cf7c60d44000f3df203510003cf7c00000f7d7518001e000075f6c60d4400003dd1835100f3cf7c
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2006789245520) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x780f7d734a80000002147020000175051c0801e000000d2a00001d7d4607400070002a04d000000002140400007d75050100001f5d4607400077d72a04d
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1834001d45fc780d00f7d15f01834f3df457c780d3cf7d15f0001df5d44c5c01e000025b3700060075f3548780d000009030001c00024c5c060d00f7d15f
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 104118734162) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30095692928) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x75f3cf7c03df00074f7d77d750f3cf00f3c000f000080000), (unpackWindows 6 3 6 0x78000181e034060d0001c0000), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2006789245520) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 104118734162) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30095692928) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 14146279207
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2c3c8cf2c00cc0df0340310003c00c0c40f2
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 14466279207
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2000f00300c400d0000c00f000c0d
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 14549479207
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc403130c7f000003c000c03cc0
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff0c330ff0033c340f2033b303
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 14552679207
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc7cc00003c00fc00031
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff0c330ff0033c340f2033b303
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 14555879207
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc343313cc4c0df3000310003c00fc00c31
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cff0c3330cc3fc00f3030cc80f203380c3
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 14559079207
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c313cc7cc00003c00fc00031
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff0c330fc30303c80cec00f303
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 14581479207
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c4331f3003c00003c00fc03fc0
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fc30f3c330ff0033c340f203fb303
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 14591079207
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034c310cc4f31f303fc00003c00fc00031
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f0f3c330ff30303c80fec00f0c3
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 14616679207
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f300fc03000c00e303b00330c8c0d00c80310003c0000340f2
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 14869479207
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c43f003fc0000310cc00f30000000f0003f0000f00
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f10f3c73cf10cfc430f1cf0c73331cfcc730f1
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ce30338ccce00f383c0dcffc4300d0303400f2
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f03ccccf330c0fc033333f38c033330ccc333
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 14872679207
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc03403310ccc733313f300003100000f0003c3033031
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0ccfcc033303ccccf3303380cceccc3400f2033c8ccce
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 14875879207
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc0d0ccb332c0c4c310003c0000c4c0d
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3ccc3f033b0cec3c8cf2f3cb033
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 14901479207
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6160000a070ba3a377603e160000a04003ba3776092e802ddd830ba00b776092e8e8ddd800003a3774801dae8dd0e1746ba3743801da02dd0e000000001005d1a000040007680004085d1a02dd0e000380b7760
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x298596ee8d104965bba344f8596ee8d192e91ba30d70ba16e8c35000f1ba30d70ba46e8c35000e5ba30d70ba0002c35000e00230d400046ee91d00011bb8a0400016ee91d92e8000b0d64ba16e8c35
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d30000162c07c5dd1bae5d317746eb974c0005bae00017714e0807c0005bae00257746eba985ddd1a5d04977746974f85ddd1a5d3e160016974f85c6ee8d1a6171bba3441258005a5da61600169740000045382
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30ba46ee6c7c2e85bb9b1e4ba46ee6c70024e8dd6ed74c3a375a3002402dd6ee4ba16ee6c75d3002dd68c07c00005a301f002dd68c00396ee697c2e80001a5c0038002697000f1bb9a5c07c3a375a3
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523830158999) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78860183761) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x746e02deee8c6ee2ddc00140010000), (unpackWindows 10 3 5 0x174c00f8c2e925d0009530b3e16092c0038000), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523830158999) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78860183761) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
