import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c104M : Machine 4 := unpackMachine4 14136335287
noncomputable def c104tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x194b0000420651e0001081f478000420b51e0001081eb6000042000000000400076000040862d80001082cb60000420
noncomputable def c104tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb51e04469319478111a4c7d1e0446931eb60111a4cb52c00010800760111a4c62d80446932cb60111a4c
noncomputable def c104tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2150436439072) c104tllll c104tlllr
noncomputable def c104tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1f19c6932cb64671a4c651f19c69318b64671a4c7d2c0446932d4b0111a4c01d919c6931eb64671a4c
noncomputable def c104tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe88cd8540004e33281000e00098540000002281652d19c6931f4b4671a4cb52d19c69300002233281
noncomputable def c104tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3111643454028) c104tllrl c104tllrr
noncomputable def c104tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1738120698444) c104tlll c104tllr
noncomputable def c104tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b1688ce2c4003a2338b13b1688ce2c68f580088b1000e00222c4ec580088b15b1600222c696580088b1
noncomputable def c104tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b280022cf6965ce338b13b280022cf56c5ce338b1a59688ce2c4003ce338b13b1738ce2c68f5ce338b1
noncomputable def c104tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2814715836593) c104tlrll c104tlrlr
noncomputable def c104tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3e938cecf4eca4e33b3d5b2938cecf68fa2233b3da5a80022cf4eca2233b3d5b2888cecf696a2233b3d
noncomputable def c104tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa59688cd9156c5a233645a3d688cd91696580086453b1600219156c58008645a3d60021914ec5a233645
noncomputable def c104tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2846034705213) c104tlrrl c104tlrrr
noncomputable def c104tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815887969085) c104tlrl c104tlrr
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021523477) c104tll c104tlr
noncomputable def c104trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b2888ce3668fa00088d9a5a80022364eca00088d95b1738cd9168f5ce33645a59738cd9156ca00088d9
noncomputable def c104trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11994e0a96a4e338d900000114e096ca4e338d9a3e888ce36696a22338d93b2938ce3668fa4e338d9
noncomputable def c104trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1566088313049) c104trlll c104trllr
noncomputable def c104trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb51e04466b994781119ae7d1e04466b9eb601119ae000119c667807601119ae62d804466bacb601119ae
noncomputable def c104trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1f19c66bacb646719ae651f19c66b98b646719ae7d2c04466bad4b01119ae01d919c66b9eb646719ae
noncomputable def c104trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1738120698286) c104trlrl c104trlrr
noncomputable def c104trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1120670) c104trll c104trlr
noncomputable def c104trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x651e0445749eb601115d2b2d8044574807601115d2652d19c66b9f4b46719aeb52d19c66b98b601115d2
noncomputable def c104trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb2d919c57498b646715d27ad919c574ad4b01115d2b51e044574994b01115d27d2c044574807646715d2
noncomputable def c104trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149498033618) c104trrll c104trrlr
noncomputable def c104trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3e80021f1ceca00087c75b280021f1df4b46715d27d1f19c574ad47c6715d2652d19c574ad4b46715d2
noncomputable def c104trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5a938cdf1d6ca4e337c7a3e938cdf1e96a22337c73b2888cdf1d6ca22337c7a3e888cdf1ceca4e337c7
noncomputable def c104trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2845952739271) c104trrrl c104trrrr
noncomputable def c104trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737253918162) c104trrl c104trrr
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3111643453870) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015170676293) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cd119c671022200200010000), (unpackWindows 20 3 5 0xb52cfa5994b52d4a3e8b650eca5a8f7d1eca3ecb63d6c62d803b2965d1eb5b16762c0038000), c104t⟩
theorem c104tllll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllll.values = true := by
  decide +kernel
theorem c104tlllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlllr.values = true := by
  decide +kernel
theorem c104tlll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2150436439072) c104tllll c104tlllr (by decide +kernel) c104tllll_closed c104tlllr_closed
theorem c104tllrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllrl.values = true := by
  decide +kernel
theorem c104tllrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllrr.values = true := by
  decide +kernel
theorem c104tllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3111643454028) c104tllrl c104tllrr (by decide +kernel) c104tllrl_closed c104tllrr_closed
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1738120698444) c104tlll c104tllr (by decide +kernel) c104tlll_closed c104tllr_closed
theorem c104tlrll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrll.values = true := by
  decide +kernel
theorem c104tlrlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrlr.values = true := by
  decide +kernel
theorem c104tlrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2814715836593) c104tlrll c104tlrlr (by decide +kernel) c104tlrll_closed c104tlrlr_closed
theorem c104tlrrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrrl.values = true := by
  decide +kernel
theorem c104tlrrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrrr.values = true := by
  decide +kernel
theorem c104tlrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2846034705213) c104tlrrl c104tlrrr (by decide +kernel) c104tlrrl_closed c104tlrrr_closed
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815887969085) c104tlrl c104tlrr (by decide +kernel) c104tlrl_closed c104tlrr_closed
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021523477) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trlll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlll.values = true := by
  decide +kernel
theorem c104trllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trllr.values = true := by
  decide +kernel
theorem c104trll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1566088313049) c104trlll c104trllr (by decide +kernel) c104trlll_closed c104trllr_closed
theorem c104trlrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlrl.values = true := by
  decide +kernel
theorem c104trlrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlrr.values = true := by
  decide +kernel
theorem c104trlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1738120698286) c104trlrl c104trlrr (by decide +kernel) c104trlrl_closed c104trlrr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1120670) c104trll c104trlr (by decide +kernel) c104trll_closed c104trlr_closed
theorem c104trrll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrll.values = true := by
  decide +kernel
theorem c104trrlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrlr.values = true := by
  decide +kernel
theorem c104trrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149498033618) c104trrll c104trrlr (by decide +kernel) c104trrll_closed c104trrlr_closed
theorem c104trrrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrrl.values = true := by
  decide +kernel
theorem c104trrrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrrr.values = true := by
  decide +kernel
theorem c104trrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2845952739271) c104trrrl c104trrrr (by decide +kernel) c104trrrl_closed c104trrrr_closed
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737253918162) c104trrl c104trrr (by decide +kernel) c104trrl_closed c104trrr_closed
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3111643453870) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015170676293) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15416335287
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2277281000e0009c56b57000bc6c76220000a0400000022813d5c00171b2b570005c6c00000000400077000040801dc044f170f57000bc6c
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5c02edb86b5a817b735000e00226e407700bb6e1ad6a02edcd407a817b7357622000168407a80bb7353d6a02edcd4f5a817b735
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 975664917) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a5db6ae8003976daba01ea5db6ae8f5a976daba00000114e080004ee538201dc05edb84f57017b6e1ad5c05edb840000113b9e
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bb0002233eaec000bdc6abb0000225eaec00008af3bb0001771aaec0005dc601eabdb6ae8f5aaf6dabaad6abdb6ae8eec000bdc6
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 989256378) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2978292152033) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x17b017689dc089800b001000140010000), (unpackWindows 10 3 5 0x2aec1dd8ad6a7ad407ad6ae3d5c03b80038000), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 975664917) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 989256378) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2978292152033) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 16696335287
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe88cd85400380088b100000008a040002233281000e00098540760111a4ca3ce0000a0594b0005a4c000000004000760000408b52c00169328f58000281
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5a80001e5ceca00087c7651e000168994780059aeb51e00166b9947800599eb51e00166780000045382a5a802cecf6d47800038200011994e08000011199e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016297372477) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11198111001000140010000), (unpackWindows 9 3 5 0x5a96652d4b50eca5a8f651e03b00038000), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016297372477) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20536335287
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33313333000310c0c4ccc000000c00030300c0cc
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cfc0cfec00fc0ff20c03433cd003c800fe
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 23096335287
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2233281000138cca06cbb4671a4c01d919c69318bb4671a4c00000008a040760111a4c62ec04469318bb0000420000000004000760000408b2ec0001082cbb0111a4c
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d9738cecf4ec580088d93b1688cecf5765a233b3d3b1738cecf4003ce338b13b160022cf400380088b1000e88cd854003ce33615000e88ce2c57658008b3d
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533845) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7646719ae62ed19c66b98bb01119ae000119c667807601119aeb2ec04466b8000004538200011994e08ec5ce338d93b1688ce365765a2338d95d9738ce364000011199e
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b2938cdf1d76a4e337c75da80021f1ceca22337c75da888cdf1d8bb466f5d2b2ed19bd74acbb010f5d201d8043d7498bb010f5d201d919bd748eca00087c7
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073928272302) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1607794198745) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cd119c671022200200010000), (unpackWindows 7 3 5 0x165d98bb00ec5d96762c0038000), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533845) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073928272302) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1607794198745) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 440335387
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31cc330cccf333c000333000003000c30300c
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0c3f203f80033334fcd0fc4c0d3c340f2
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1080335387
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c70cccc300cccf330c0cf033000003000030300c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330fc80fe30ccccd3f34c0d3cc43f13c340f2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1336335487
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d975c6b319575d77aac755d75deab00760111acc755c00010819570117aac000000004000760000408655c0001081d570117aac
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeca8008bb9000e00222c4003a2eb8b1000ebbae2c4003a233615000088cca040002e33281000e0009854003ae33615
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x655c045d758000011199e000175c667807601175d6abaabbaeee400000453823b2a8baeee6aeaa2ebbb93b2abbaeee40004665382
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aeaaeeb75f3b2abbadd1eaea800875fabaa8badd7ceca800874701d975dd7599575d775d6755d75dd758ecaa2eb747
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016219854294) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166173113) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x175dc08bae33446775c4088aeeb45d600200010000), (unpackWindows 7 3 5 0x15754ecabaae655c03b00038000), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016219854294) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166173113) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 2616335487
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a04ee60053bd401dc044ef518c60053bd400000000402f97000010001dc0001021cc60053bd4
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75f2000a6e5d7c800072d65f2000a6e5d7800005a165e000016240038002715000e89d5c5597c800072d
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36131457) c112tll c112tlr
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bae002213d8cb800284f732e000a13dccb8053ae63bae002f3098cb8053ae63bae014eb998cb800bcc200013a94e080000113a9e01dc29d59758c60a7565d731829d5974ee60a7565d00000114e09ccb800bcc2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939559353) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x113a811300a600200010000), (unpackWindows 11 3 5 0xebe597c9dd7732ec65c0771dcc7318c6300038000), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36131457) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939559353) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 3896335487
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc40ff10ffc433f1cc3c403f1ccfc73031000c4303130ff0000030000c0fc33ff030f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f30cfccf3ccffe30ff80ffecc03cc0fe300f800fe003c833cd0ff34c03203fc803fe
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 9016335487
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4000d300c430313c0c400fc303f0c000000030000f00000031
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03c0ff2003f830fe0cf3400f20c034f00d00f3430f2
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 10296335487
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc303f0ccfc30ff0c30000000c00033000cf00
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0340ff10c0343cf10c0c43c310c3c403f1
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f8c33e33cf8c03e0ff3400f203fc8cc3e
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0fcc03f3c0fccc3f30cf
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 14136335487
noncomputable def c116tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19578111aac656c0001081f5b0000420b56c0001081f578000420000000004000760000408655e0001082d578000420
noncomputable def c116tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f5b4571aac7d5f15c6ab2d57c571aac656d15c6ab2d5b0111aacb55e0446ab195b0111aac7d6c0446ab1957c571aac
noncomputable def c116tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153793002156) c116tlll c116tllr
noncomputable def c116tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x380088b1000e0009854003a233615000eb8cd854000223328101d80446b300764571acc00000008a040002e33281
noncomputable def c116tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b2ab8aecf6afaa22bb3dadaa88aecf6b6a8008b3d000eb8ae2c4eca8008b3dabea0022cf4ecaa22bb3d
noncomputable def c116tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 975354033) c116tlrl c116tlrr
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3116876896940) c116tll c116tlr
noncomputable def c116trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afaae2b8d9abea88ae366b6aa22b8d93b2ab8ae366b6a80088d9adaab8aecf4eca80088d9abea0022364ecaa22b8d9
noncomputable def c116trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb55e044575995781115d67d5e0445758000457199e00000114e0800046653820000044667807601115d6
noncomputable def c116trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2983574288601) c116trll c116trlr
noncomputable def c116trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5b45715d6b55f15c575995b45715d67d6d15c5759957c5715d67d6c044575ad5b01115d601d915c5759f57c5715d6
noncomputable def c116trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xadaab8adf1cecaae2b7c7abeab8adf1eafaa22b7c7abea0021f1eb6a80087c73b2a88adf1eb6aa22b7c7
noncomputable def c116trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016430888903) c116trrl c116trrr
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1742415664598) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953509518141) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2e33446715c4088ae2b445600200010000), (unpackWindows 12 3 5 0xb56cfad995b56d5abea7656d57beaf655e03b00038000), c116t⟩
theorem c116tlll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlll.values = true := by
  decide +kernel
theorem c116tllr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tllr.values = true := by
  decide +kernel
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153793002156) c116tlll c116tllr (by decide +kernel) c116tlll_closed c116tllr_closed
theorem c116tlrl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlrl.values = true := by
  decide +kernel
theorem c116tlrr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlrr.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 975354033) c116tlrl c116tlrr (by decide +kernel) c116tlrl_closed c116tlrr_closed
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3116876896940) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trll.values = true := by
  decide +kernel
theorem c116trlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trlr.values = true := by
  decide +kernel
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2983574288601) c116trll c116trlr (by decide +kernel) c116trll_closed c116trlr_closed
theorem c116trrl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trrl.values = true := by
  decide +kernel
theorem c116trrr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trrr.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016430888903) c116trrl c116trrr (by decide +kernel) c116trrl_closed c116trrr_closed
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1742415664598) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953509518141) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 15416335487
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d7880005a1000e00226e4003800271500000008a040002275281000e89d5c55cc60005be43b98002ef900770113bd400000000400077000040863180016f919788000281
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x732e00022bceeb80088cf732e0017318eeb800bcc6632e000225c0004ea53820000044ea78077017965d731802e5974ee600b965d00000114e098cb8005cc6
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702418421341) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x89d4089800b001000140010000), (unpackWindows 9 3 5 0x1dd7732ec65c0771dcc7318c6300038000), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702418421341) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 16696335487
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe88cd85400380088b100000008a040002233281000e00098540760111accabce0000a0595b0005acc000000004000760000408b56c0016b32af58000281
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadaa0001e5ceca80087c7655e000168995780059aeb55e00166b9957800599eb55e00166780000045382adaa02cecf6d57800038200011994e08000011199e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016431590205) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11198111001000140010000), (unpackWindows 9 3 5 0x5ab6656d5b54ecadaaf655e03b00038000), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016431590205) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 20536335487
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fb303f0cf3400f203fc8303100fc4c0fc00000c000000c4300d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 23096335487
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4300d00fc433f103fc4cffc000c4c0fc00000c00030ff03031
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfff3fff33ffb303fcc3fcc0fe30ff80ff20ff3400f2003f80ffe
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 440335587
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff00310cf333cc3f30c0cf003000003000cc0303c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc30fc80fe030cccd3f34c0d3cc43f13c340f2
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1080335587
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c43fcccf30fccff03c0cf033000003000c30303c
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30fc80fe33ccccd3f34c0d3cc43f13c340f2
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 123535287
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c337f0cd0c334300dcc03730cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30003303fbc0fe003f8f3f2fcfcb00fe0cfc8c3f2f0fc803f2303cbc0f2c0fcb33f2
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 187535287
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c337f0cd0c334300dcc03730cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30003303fbc0fe003f8f3f2fcfcb00fe0cfc8c3f2f0fc803f2303cbc0f2c0fcb33f2
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 251535287
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cbf0cd000cb30cdcc03430cd3c3373031c00c43031f0030000030000c00c000c4300d
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30003303fbc0fe003f8f3f2fcfcb00fe0cfc8c3f2f0fc803f2303cbc0f2c0fcb33f2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 315535287
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cbf0cd003cb30cdcc03430cd3c3373031c00c43031f0030000030000c00c000c4300d
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30003f03f80003c03fbf3f2003f8c0feccfcbc3f20cfcb03f2f03c803f230fc8f3f2
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 443535287
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfec000c30cd003c803f2000c4303100000c00030030300d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 571535287
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc33730310c03430cdf0030003100000c000300303031
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c00fe303fbc0fe0cfc8f3f2f00c800f200fcbf3f2
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 763535287
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c40031c00c4c00c00000c0000c003c00c
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33730cd3c337300d00037000d0c03430cd
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c129tll c129tlr
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00ccc0fef03f800fe3cfcbf3f2c03f833f230fcbc3f200fcb00f2303cbc0f2c0fcb33f2
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 827535287
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c337f0cd0c334300dcc03730cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033303fbc0fe003f8f3f2fcfcb00fe0cfc8c3f2f0fc803f2303cbc0f2c0fcb33f2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 955535287
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c700310c0c7c00c00000c000300300031
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03c8f0cdcc03430cdcc337f0cd
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c131tll c131tlr
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc30333c0cfc0fec03f8c0fec00cff3f2ccfc8f3f2f0fc803f2c0fc8c3f20cfc800fe
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1083535287
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc43f3133c3000310c0c4cfc030030c0c000000c00030f00c30c
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c3fcf0033c03cf0cf300fc800fe0c3343ccd003c80cfe
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1147535287
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d0c0c4c0f1f03c7c00c00000c000300300031
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300333cfcbf3f2003f803f23c337f0cd003c833f2
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1211535287
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cd0c037300d0c33400310c0c4c00c00000c000f00333031
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fec00cff3f2003f8c0fe0cfcb33f2303cbc0f200fc8f3f2
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 315535387
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc00c43031cc0c7c00c00000c000300300031
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2c03c8c0f2f03cbf0cd0c33730cd3c33400f2
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fefcfc800fec03fb33f230fcbc3f20cfc8f3f2
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00f30033c00fc0030000f00033000c3003
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 443535387
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300c3f233340f203f803130c400c0003000c030c0d
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 955535387
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cc00fe003c803f20c0cc30310c034c00c00000c000000c430cd
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1083535387
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c033003103030c00003000cc0300c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330fc80fe30ccccd3cc4c0d3c340f2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 123535487
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33730310c03430cdf00f0003100000c000300f03031
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c00fe303fbc0feccfc8f3f2003c803f20cfcbf3f2
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 251535487
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc33730310c03430cdf00f0003100000c000300f03031
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c00fe303fbc0feccfc8f3f2003c803f20cfcbf3f2
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 315535487
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c700310c0c7c03c00000c000300f00031
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03c8f0cdcc03430cdcc337f0cd
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c141tll c141tlr
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc00f00033000fc0fec03f8c0fe0000ff3f2ccfc8f3f2f0fc803f2c0fc8c3f20cfc800fe
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 443535487
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfecc00c30cd003c803f2000c4303100000c000300f0300d
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 763535487
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0c3343031cc0c4300d300f3c03c00000c0003c0000031
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fecc0cff3f2003f8c0fe0cfcb33f2fc33400f200fc8f3f2
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 955535487
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc33730310c03430cdf00f0003100000c000300f03031
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0ccc0fef03fb30333cfcbf3f200fc833f2ccfc800fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1147535487
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031f00f00031c00c7003c00000c000000f0c03c
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdf033430cdcc33700cd0c037300d00334c0cd
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f2c0fc8c3f2f0fcbc0f2003cb00f2303c803f2
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfc0fe0c0cf00fe3cfcbf3f2003f8c0fe
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1211535487
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0c0c4300d0c337c03c00000c000300f00031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033003f8c0fef03f8f3f2003c803f20cfcbf3f2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 443535587
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f033cccf330000030000c030c0
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30fc80fe030cccd3cc4c0d3c340f2
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1083535587
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0031ccf30fc0ff03c0cf033000003000c30303c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30fc80fe33ccccd3f34c0d0cc4f313c340f2
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 126735227
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0d03c80fe033003100030000030c31
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 126735247
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0d03c80fe00c4c310003000033000d
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 126735267
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c03e00c80f203f803130c400c00030000330c0d
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 126735327
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c33c34f3130340f200c70c003303000003000cc00c31
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 126735347
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c33c34f3130340f230c40cc00c73000003000c300331
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 126735367
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c303c8c0d0cc80fe33c403130c40cc00030000f30ff1
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 126735387
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0c0cf0d3cc4c0d03c8c3103300310300000c003300c300331
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 126735427
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3130340f230f00fc0003000f000031
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 126735447
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f203f8031000300003f0c31
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 126735527
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33c003f30c00003000cc003c0
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8c0d30c43313cc4f0d
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 126735547
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c73fc00c4c3103f30fc0003000c0f03fc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc80fe0ff8fcd3fc4c0d33340f2
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
