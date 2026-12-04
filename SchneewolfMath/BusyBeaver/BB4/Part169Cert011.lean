import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c523M : Machine 4 := unpackMachine4 20874877217
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28006ba90000d40ca0400035e32810000dc55a54002c9b8aa80000000060000055a8180000126bc6000000003281
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438aae55b26dd01540000c08aae00126dd2ab8004af04aae55b2bc1000a0049b74002d5b26dd
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760982441) c523tll c523tlr
noncomputable def c523trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57200002528055024de3e0154d9378f8aae0012836000b26bd43805b800091a01558ab7488aae55b2836
noncomputable def c523trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154d9371cc000364d797015409371cc00062ad40357218ab65295cbe2ad94a016f8ab65a8000024d797
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497735629130) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760907022) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24dc3715ab64004a4d7e2ad6c9a0936ad40000), (unpackWindows 4 3 5 0x2ab802a80028000), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760982441) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trl.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trr.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497735629130) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760907022) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 20938877217
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8c41709b9000a001a684002c1749a12a3000426e4000000328100000000600000416d180000165b46000002da3281
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8c001072e000b05b5038002d96d40e0166000206805400003022a300041734a8c41705cd000b05d9734002800040e
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671155661) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11872e0b84246260002109187020b8424626082e1080542ecbc362a3105d9cb8054020bc360150b82f0d91870000842
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150b82e98c0002ecb6970150082e98d1872e0b85a0166082ed48059ae0bb52461c082e168000020b697
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205189261378) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724844349230) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x417682e00042cb6c16d5d96b82c1058000), (unpackWindows 4 3 5 0x2a3002a00028000), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671155661) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205189261378) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724844349230) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 21002877217
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad0012ac10000d449a540003716695000a001aaa400035e32810000000060000049af1800000000ca040003506281
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb26bd43800059a8302000a00014380550000302000a0049b54aad00126d52ab4d449b5400049a8302
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733689752257) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15aa800094a015409374f8055224dd3e56a00002528aad0012836000b26a2468002d9a891a000b26e2ca8aad3512836
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15489371ac000024d797015409371ac000224d40356ab26a25295a859a894a56ab66a252800062cd403
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488283404618) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293411098) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126e1b8b3512002526bf166a24d049b66a24d40000), (unpackWindows 4 3 5 0x2ab402a80028000), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733689752257) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488283404618) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293411098) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 21066877217
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8c41705cd2a30004173405441705cd2a30ba426e4a8c00109b92a3105c26e400280105cd0001468ca0400000032810000b68ca040002e8d18000000000600000416d18000014a3460000280069a1
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x150082f0d80542e0bc362a3105c1cb8059800081a2a300041cb8a8c2e9072e000aba35038002800040e000b05b50380542e969e12a30ba4173405441769e101500000c08002d28d40e
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22597404109) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a30082ed48a8c2e0bb52461d05d2109187520b8424627482e109189c174842461cb82e109187020b8424626082e1091870000842015105d30d80542e94c3646260002109189ae0b842
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x150b82e98c054520ba63000b05d288c002ae0ba23000b482e88c054020ba63000105d1a5ca89c17485a0000082da5ca89ae0b85a2a3105d2d48a89820b85a2a27482e1680002e94697
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724861762386) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22634609718) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d2905d1748417000214a35746c16da416b82c1058000), (unpackWindows 4 3 5 0x2a3002a00028000), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22597404109) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724861762386) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22634609718) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 21258877217
noncomputable def c527tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ecde3dba857b348f6ea0002de3dba857a578f6ea0002d23dba80000000060000051af180000178f46015e9523dba8
noncomputable def c527tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x131ede2d64ad80148b5cab600522d40028006ca90000d78ca0400047a328100011edda54aad80148b5
noncomputable def c527tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c527tlll c527tllr
noncomputable def c527tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280146e52abd1edf3264af47b7cc9cabd1edf3264af0014cc992b71ede2d72adc7b78b52abc00533272af0014cc9
noncomputable def c527tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb46bd4380550000302000a000143a4af47b76e592bc0051b972af00146e52abd1eddb972af47b76e5
noncomputable def c527tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734171055845) c527tlrl c527tlrr
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733843519669) c527tll c527tlr
noncomputable def c527trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24af47b794692bc005251b2af00149462abd1ede518055028df3e000b78f543805c8000a1a2abc00524d8aaf0014946
noncomputable def c527trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf4940a47dd95ecde3d55e01540a47dd95ecd23d55e57a400029495ec8000a5257a548f55795e95e3d55e
noncomputable def c527trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3483025242438) c527trll c527trlr
noncomputable def c527trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d950291eef0001dbc7a9c0550291eeff4940a47bbc00076ed4830155dbc7ddbd2576f1f76f655dbc7dd8000028d797
noncomputable def c527trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf655dbb77ec05576eddfbf495dbb77efd25028ddfbf495dbc7bbfd9576f1eef01540a377efd95028ddfb
noncomputable def c527trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22941736687) c527trrl c527trrr
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4231887658870) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757323022) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e3da47b1edc00a76f1052346bc1468000), (unpackWindows 10 3 5 0x32af495e2abcaf655e97b2af49402a80028000), c527t⟩
theorem c527tlll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlll.values = true := by
  decide +kernel
theorem c527tllr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tllr.values = true := by
  decide +kernel
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c527tlll c527tllr (by decide +kernel) c527tlll_closed c527tllr_closed
theorem c527tlrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrl.values = true := by
  decide +kernel
theorem c527tlrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrr.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734171055845) c527tlrl c527tlrr (by decide +kernel) c527tlrl_closed c527tlrr_closed
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733843519669) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trll.values = true := by
  decide +kernel
theorem c527trlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trlr.values = true := by
  decide +kernel
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3483025242438) c527trll c527trlr (by decide +kernel) c527trll_closed c527trlr_closed
theorem c527trrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrl.values = true := by
  decide +kernel
theorem c527trrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrr.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22941736687) c527trrl c527trrr (by decide +kernel) c527trrl_closed c527trrr_closed
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4231887658870) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757323022) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 21322877217
noncomputable def c528tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x566f56eeaa15c855bbaa8026f56eeaa009855bbaa8572f26eeaa0002d5bbaa8566156eeaa009bc9bbaa8566126eeaa15c849bbaa8000b26eeaa00000000180000126bc60000055bb180026126eeaa159bc9bbaa8
noncomputable def c528tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eacb775bc12ab2ddd6f060acb775bc1bab8004af04aae0012bc182b8004af04004b775bc182b2004af040028006ba92ab2004af0400037632810000000ca0400035e32810000ddd5a56eac8012bc1
noncomputable def c528tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497825524392) c528tlll c528tllr
noncomputable def c528tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbab8ddd5b74aae37756dd82b8ddd5b760acb7756dd0012ddd5b74aacb7756ddbab2ddd5b760ae00126ddbab20049b74aae00126dd2ab20049b760ae3775bc1bab8ddd6f0400280126dd82b20049b76eae00126dd
noncomputable def c528tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eacb7758362ab2ddd60da0acb775836bab8004a0d8aae001283682b8004a0d8004b77583682b2004a0d805b800091a2ab2004a0d8002c9bb50e000a0001438002c9af50e000b56ed43aeac8012836
noncomputable def c528tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c528tlrl c528tlrr
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733960690625) c528tll c528tlr
noncomputable def c528trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x572156ed55809855bb556566156ed55959bc9bb556572126ed55809bc9bb556572f26ed55809849bb556566e00025295cb800094a5660000252a0ae3775836bab8ddd60d8055024de3e5720000252959849bb556
noncomputable def c528trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33756eade6ee415bab79b93756eade6e4c15bab79bb975024de6e0155bab79bb3056eade6e4dd409379bb305024de6ee41409379b8055024de6e566f56ed5595cbd5bb5564c1409379bb375024de6e
noncomputable def c528trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41831609686) c528trll c528trlr
noncomputable def c528trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13756eadde7cc15bab779f9056eadde70155bab779f375024dde7e5d4093779d3056eadde7e414093779d305024dde7cc14093779c0006eadda70001bab520c000024d7970154093779d375024dde7
noncomputable def c528trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x39756eadcf34dd5bab73cf3756eadcf3cc15bab73cc0556eadcf34c15bab73cf9056eadcf3cdd409373cf905024dcf34dd409373cd305024dcf3e5d5bab779c055024dcf3cc1409373cf975024dcf3
noncomputable def c528trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3536216317415) c528trrl c528trrr
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948533177966) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733960689718) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab7726edbba8012935fbab41268000), (unpackWindows 22 3 5 0x2eae415c2ab975660ac9559572eacdc09bab90566004c397566ea4dd5c82b305260a015400240028000), c528t⟩
theorem c528tlll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlll.values = true := by
  decide +kernel
theorem c528tllr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tllr.values = true := by
  decide +kernel
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497825524392) c528tlll c528tllr (by decide +kernel) c528tlll_closed c528tllr_closed
theorem c528tlrl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlrl.values = true := by
  decide +kernel
theorem c528tlrr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlrr.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c528tlrl c528tlrr (by decide +kernel) c528tlrl_closed c528tlrr_closed
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733960690625) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trll.values = true := by
  decide +kernel
theorem c528trlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trlr.values = true := by
  decide +kernel
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41831609686) c528trll c528trlr (by decide +kernel) c528trll_closed c528trlr_closed
theorem c528trrl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trrl.values = true := by
  decide +kernel
theorem c528trrr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trrr.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3536216317415) c528trrl c528trrr (by decide +kernel) c528trrl_closed c528trrr_closed
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948533177966) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733960689718) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 21514877217
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad0012bc10000dcd5a540028006ba90000d48ca055abd5b9aa80000000ca0400035e3281000b56e6aa15a849b9aa856af26e6aa000049af1800000000060000055a9180000b26e6aa15a855b9aa8
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050ebab4dcd5b7405500003022ab4dcd5b76ead00126dd2ab80049b760ad37356dd2ab40049b76ead3735bc1000a0049b74aad3735bc1bab4004af04aae0012bc182b4dcd6f060ad00126dd
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245462666177) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15a849b955656ae00025295cb800094a56a0000252aead3735836015409378f95c8000094a2ab4dcd60daead00128362ab8004a0d805566add26000b26bd43805b800091a82b4004a0da0ad3735836
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55024dcf3d4159ab73af57566adcebd5d409373ac055024dcebd41409373ac05566adceb00019ab520f50566add66d5d59ab759b505024dd6656a156e55595abd5b9556d5d40937598000024d797
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489222997334) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760911118) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55b99372dcd400949afcd5a0936ad48000), (unpackWindows 11 3 5 0x5572ead415a2ab4ad5d5a86aead41402a80028000), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245462666177) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489222997334) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760911118) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 21578877217
noncomputable def c530tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d3b00109b9c4ec00426e70eb00109b9000b55d6686ceb00109b92cec00426e40002da3281000a001a684000556d18000000000600000416d1800000000ca04002c1759a1
noncomputable def c530tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8c55759b9000a0041736d3b55759b9c3ad55d66e4b3b55759b9c4ed55d66e713b41759b92a3105d66e4b3b41759b9b3ad05d66e70eb41759b9b4ed05d66e6ceb55759b9
noncomputable def c530tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724775799225) c530tlll c530tllr
noncomputable def c530tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8c41755cd000b55d5736d3b41755cdc3ad05d5734b3b41755cdc4ed05d5734a8c00105cd000b05d5736d3b00105cdc3ac0041734b3b00105cdc4ec0041736ceb41755cd
noncomputable def c530tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30eb001072e2cec0041cb8059800081a000b05b5038002d56d40eb3ac0041cb8a8c55755cd01500000c0ad3b55755cdc3ad55d5734b3b55755cdc4ed55d5734002800040e
noncomputable def c530tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086828918221) c530tlrl c530tlrr
noncomputable def c530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086739375565) c530tll c530tlr
noncomputable def c530trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d3b557572ec4ed55d5cbb0eb557572e2a3105d5cbaceb557572e2ced55d5cb8b3b417572eb4ed05d5cbaceb417572ec4ec0041cb8a8c001072ec3ad05d5cbb13b417572e
noncomputable def c530trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59820bb5675a6082ed5a767020bb5646260002109d67020bb56461c082ed59187000084275a60002109d6700008420150082f0d80542eabc369d9c000210a7698000842
noncomputable def c530trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724865341230) c530trll c530trlr
noncomputable def c530trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2767020badb461c082eb6c0002eab6974626baaed58000020b697759c082eb6c059aeabb5675a6baaed5a7672eabb564626082ed59d672eabb56461cbaaed5a769aeabb56
noncomputable def c530trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150082eb8c0542eabae375a6baaeb6e769aeabadb4626baaeb6e7672eabadb461cbaaeb6d189820badb75a6082eb6e769820badb759cbaaeb6c059aeabadb
noncomputable def c530trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24027118299) c530trrl c530trrr
noncomputable def c530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708381678422) c530trl c530trr
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108214212398) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaeb05d4008556d82dabaac1058000), (unpackWindows 16 3 5 0x2a3189dad3b1676c3ad6759189ced375a602cd1874ece759c02a00028000), c530t⟩
theorem c530tlll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlll.values = true := by
  decide +kernel
theorem c530tllr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tllr.values = true := by
  decide +kernel
theorem c530tll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724775799225) c530tlll c530tllr (by decide +kernel) c530tlll_closed c530tllr_closed
theorem c530tlrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrl.values = true := by
  decide +kernel
theorem c530tlrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrr.values = true := by
  decide +kernel
theorem c530tlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086828918221) c530tlrl c530tlrr (by decide +kernel) c530tlrl_closed c530tlrr_closed
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086739375565) c530tll c530tlr (by decide +kernel) c530tll_closed c530tlr_closed
theorem c530trll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trll.values = true := by
  decide +kernel
theorem c530trlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trlr.values = true := by
  decide +kernel
theorem c530trl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724865341230) c530trll c530trlr (by decide +kernel) c530trll_closed c530trlr_closed
theorem c530trrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrl.values = true := by
  decide +kernel
theorem c530trrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrr.values = true := by
  decide +kernel
theorem c530trr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24027118299) c530trrl c530trrr (by decide +kernel) c530trrl_closed c530trrr_closed
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708381678422) c530trl c530trr (by decide +kernel) c530trl_closed c530trr_closed
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108214212398) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 21642877217
noncomputable def c531tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad0012ac10000d4c9a540003736695000a001aaa400035e32810000000060000049af1800000000ca040003526281
noncomputable def c531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb26bd43800059a9302000a00014380550000302000a0049b54aad00126d52ab4d4c9b5400049a9302
noncomputable def c531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733689883329) c531tll c531tlr
noncomputable def c531trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15aa800094a015409374f8055264dd3e56a00002528aad0012836000b26a6468002d9a991a000b26e6ca8aad3532836
noncomputable def c531trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15499373ac000024d797015409373ac000264d48356ab26a65295a859a994a56ab66a652800066cd483
noncomputable def c531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488283408714) c531trl c531trr
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293411098) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126e5b9b3532002526bf366a64d049b66a64d48000), (unpackWindows 4 3 5 0x2ab402a80028000), c531t⟩
theorem c531tll_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tll.values = true := by
  decide +kernel
theorem c531tlr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tlr.values = true := by
  decide +kernel
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733689883329) c531tll c531tlr (by decide +kernel) c531tll_closed c531tlr_closed
theorem c531trl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trl.values = true := by
  decide +kernel
theorem c531trr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trr.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488283408714) c531trl c531trr (by decide +kernel) c531trl_closed c531trr_closed
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293411098) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 21706877217
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001038a8c00105cd01500000c0ad6b00105cd2a3000426e400280105cdc5ac0041736d6b00109b90001568ca0400280069a10000000ca040000000180000105b460000056ad1800000b68ca0716b00109b9
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ad05d6d5b16b020bb56462c082ed591898000842461c000210ad698000842b5ac082ed5805456b5c360150082f0d80542eb5c36c5ac0041cb8002d6ad40e0166000206ad6b001072e2a300041cbad670000842
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739693582) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ac082eb6c002c175aa3000b5ad6a8c0002eb56972a315ad6d58000020b69700015ad5a5f16b56b5b562a30bad6d5ad6b56b5b56c5acbad6d5918b4175b562a3105d6d5ad6b2eb5b56462cbad6d5918b56b5b56
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1515ad6b8c054020bae30150bad6b8d18b56b5adbb5ad5ad6b6f16b56b5adb2a315ad6b6d18b2eb5adbb5acbad6b6f16b2eb5adb462d05d6b6d18b020badbb5ad05d6b6f16b4175adb2a3105d6b6ca8c2eb5adb
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395979098843) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3396045593430) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xad6abad60ba8010ad5b05b41058000), (unpackWindows 7 3 5 0x546118b62d6b5ac02a00028000), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739693582) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395979098843) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3396045593430) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 23434877217
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00b3020cf4f3dc008f3103c4c3100c03300cc4c3d
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fffc23038f0e0f0b3c2c308cc2f308fc2
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 24074877217
noncomputable def c534tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abd5b9aa856af26e6aa0002d5b9aa856a156e6aa0002c9b9aa80000000060000049a9180000156a46015a849b9aa8
noncomputable def c534tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35f2bc12ab4004af060ad0012bc1bab4004af0400037356950000d48ca0400035e62810000d7c9a540028006ba9
noncomputable def c534tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c534tlll c534tllr
noncomputable def c534tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35f26dd2ab40049b760ad00126ddbab40049b76ead3735bc1bab4d7caf04aad3735bc182b4dcd6f0400280126dd
noncomputable def c534tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5a950e000126bcc08002800050e000b26a543aead37356ddbab4d7c9b74aad37356dd82b4dcd5b740550000302
noncomputable def c534tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519156957) c534tlrl c534tlrr
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519158209) c534tll c534tlr
noncomputable def c534trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad35f283682b4004a0daead00128362ab4d7ca0d805566add26000b26be468055024dd260154f937498aad0012836
noncomputable def c534trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abc9b955656a126be5295abc9af94a56a126e55595a8000094a2ab4dcd60da0ad3735836bab4dcd60d95ab800094a
noncomputable def c534trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207591831606) c534trll c534trlr
noncomputable def c534trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66ad483d4159ab759b57566add660000f93520f5053e4dd6656af56e555b505024dd66d5d4093759b5753e4dd66
noncomputable def c534trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357566adcebd5d4f9373ac05566adcebd4159ab73ac0553e4dceb015409373af505024dcebd5d409373af5053e4dceb
noncomputable def c534trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2414487) c534trrl c534trrr
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488296056150) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561846554) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab7326e5b9ab5f2002526bf356be4d049b56a64d48000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c534t⟩
theorem c534tlll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlll.values = true := by
  decide +kernel
theorem c534tllr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tllr.values = true := by
  decide +kernel
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c534tlll c534tllr (by decide +kernel) c534tlll_closed c534tllr_closed
theorem c534tlrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrl.values = true := by
  decide +kernel
theorem c534tlrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrr.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519156957) c534tlrl c534tlrr (by decide +kernel) c534tlrl_closed c534tlrr_closed
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519158209) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trll.values = true := by
  decide +kernel
theorem c534trlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trlr.values = true := by
  decide +kernel
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207591831606) c534trll c534trlr (by decide +kernel) c534trll_closed c534trlr_closed
theorem c534trrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrl.values = true := by
  decide +kernel
theorem c534trrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrr.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2414487) c534trrl c534trrr (by decide +kernel) c534trrl_closed c534trrr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488296056150) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561846554) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 24714877217
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f4f3dc008f3100c033030c40f1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e0f0f3c2fc0b0c2f30bfc2
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
