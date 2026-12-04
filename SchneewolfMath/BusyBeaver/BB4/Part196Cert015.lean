import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1311M : Machine 4 := unpackMachine4 4312775217
noncomputable def c1311tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc00ff00ffc03cf0000c030f0cc3c33cf0
noncomputable def c1311tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc733310fcc40331cc0c43c31cf0c43331
noncomputable def c1311tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1311tlll c1311tllr
noncomputable def c1311tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff403fd30ff4c33d03fc4c03d330f4cf3d
noncomputable def c1311tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc80cf2333c8cf32300c8cc3230cc8c0f2
noncomputable def c1311tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1311tlrl c1311tlrr
noncomputable def c1311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1311tll c1311tlr
noncomputable def c1311trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30338cf0e00338cc0e03fc8cff230038c30e
noncomputable def c1311trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30f3303cfc0f300333338c3ce33f3b3c03
noncomputable def c1311trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1311trll c1311trlr
noncomputable def c1311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f3ccfcc33c3ccf0cf3f3f0fccc3c3f0fcf03f33c3cff0f300f0cc3c30cf
noncomputable def c1311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c1311trl c1311trr
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1311t⟩
theorem c1311tlll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlll.values = true := by
  decide +kernel
theorem c1311tllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllr.values = true := by
  decide +kernel
theorem c1311tll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1311tlll c1311tllr (by decide +kernel) c1311tlll_closed c1311tllr_closed
theorem c1311tlrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrl.values = true := by
  decide +kernel
theorem c1311tlrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrr.values = true := by
  decide +kernel
theorem c1311tlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1311tlrl c1311tlrr (by decide +kernel) c1311tlrl_closed c1311tlrr_closed
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1311tll c1311tlr (by decide +kernel) c1311tll_closed c1311tlr_closed
theorem c1311trll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trll.values = true := by
  decide +kernel
theorem c1311trlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlr.values = true := by
  decide +kernel
theorem c1311trl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1311trll c1311trlr (by decide +kernel) c1311trll_closed c1311trlr_closed
theorem c1311trr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trr.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c1311trl c1311trr (by decide +kernel) c1311trl_closed c1311trr_closed
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 4376647217
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc403310ccc43c31000c03031cc0c73c31
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccf200fc8c0f2300c8cc3230cc80cf2
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1312tll c1312tlr
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33f330f0c33f3c0fcf30f300f0cc3f3303cc00f3c0303338c30e00338c0ce3333b30c3
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 4440647217
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19080000aa284200002a88076000050e0000055dc7a6c80000aa2000e002aec400000653820000000060000000032810000abb8a040005dc5382
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x210800088573b26002997d936000884f9b20002215d9080008857842a000100c003800361701d8055e6ea6c98000403642a000100c003aaee617
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732482435498) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755dc00280018000), (unpackWindows 8 3 5 0x3b2708419084d9064d803b00038000), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732482435498) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 4568663217
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe00332e6d1700003823baa000ec95d5b000050d8b8e000ec96aea8003b250000ccc8a06b6500002810000000ca05d54800018000000000601c7480001803d940000a05c7b000050d
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeccc9c5ceea800c767ada20001c5eaea80004833da20001c5c003800371701dc0666b29d5b00058aa755c0002ac8000019991e00019914e08077000060e71ec00162aa2e38000483
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x199666400300018000), (unpackWindows 12 3 5 0x756ce3daaea9dd5ada27b45d575a2e01dd171c0038000), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 4568671217
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b26a7c2ec4003c2f0bb1000e002aec4003a9f0bb13b26a7c2ec400042f02813b26000e89400000032810000000060193480001800000abc0a066c98003a25
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64d800026a9936014f9c20000055e0780003e1781e0001785e0780005e0538201d8000143a6c9800a7d19b270bc2ec4ec9800a7d100000194e0993a000050e
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016232610737) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64d9785e13a6c9800048301d8f85e1399363e1784e01d9785e1399365e179c201d8053e1399363e179c264d8055e7080763e179c201d9785e709936014f84e
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec9c2f065f9b270bc197e6c9a9f065f3b26abc197e6c9aaf065f3b26002997e6c9800a65f000eabc185c003c2f06179b2600298fcec9a9f065f
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537943) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31676791234) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bbe1702af0bc157829f0029e00280018000), (unpackWindows 6 3 5 0x26c99d9364d803b00038000), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016232610737) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537943) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31676791234) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 4568679217
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d180000e0800000653829ba6000e894003800abb93d180000e080002af0281a30e000e895d3480001800000000060187480001800000000ca04ee98003a25
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaf07173ba60029d7d87a000060f74e8000183c003800371701dc055e70a8c3800048301dc0001438000015781e74dc00026aa6e98000483
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98587522) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e000280018000), (unpackWindows 11 3 5 0xe9d187a4dd33ba6e9b80774e8c3d19461c0038000), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98587522) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 4568719217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dc0001438000015b91e00000194e08003800adb9a4580000e080006e453823bae000f0940002b722818b0e000f095d7480001800000000060187480001800000000ca06eeb8003c25
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x75dc01e297ceeb800a76fa45801e287c0038003717000eadc9c5c0770078a5f6522000183e2c38000483bbae000120ceea00038e201dc056ef2a2ca00038e2bba8000e389d48800060f
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024808647594) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15b56e400280018000), (unpackWindows 13 3 5 0x5dd73baf7750eea45947522ca45d7700eea459161c0038000), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024808647594) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 4568743217
noncomputable def c1318tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x101df00000b0d41d7c00002c3400003216050100001485814040000621605011df2c00001405d7cb000005010000000000c0101c90000030041d2400000c0000000000c501
noncomputable def c1318tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73a1621411d074e858850400076db521411d075b6d48505d41d6db521410001c000c8504741d0053a1417501c00037c94741d0000df257507400037c95d41d0053a141
noncomputable def c1318tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289515519678237) c1318tlll c1318tllr
noncomputable def c1318tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d4170056db510074056d45dd501d300015b5141d4c00056d4474170056db510001d88588504741d621621410001d48588504741d521621417507548588505d41d62162141
noncomputable def c1318tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x8588581e4077c000550b801d000000c0e000000321607800006d48581e41d4000001c080000003147027501c01544df4741d0055137d7507401544df4000085814702
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289515519678325) c1318tlrl c1318tlrr
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514696970379585) c1318tll c1318tlr
noncomputable def c1318trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1075000c85d620074053a1758801d015b6d45e41d4056db517801d000c85d621d074015b5139d41d0056d44e41d40000074c9075000015d3a7501c015b5139075015b6dd52
noncomputable def c1318trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d08588587641d42162161d9075014e8587600741b52161d907506d48587641d4216217589075000014e6e00741b521758907506d485d62007421621758801d014e85876
noncomputable def c1318trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289515506261346) c1318trll c1318trlr
noncomputable def c1318trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d41d000310871d074014e421c00076216101775074015b41bc741d000310870001cc858405c00073a161017750740000240dd41d000010170001c0003405c000752161017
noncomputable def c1318trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x750758858421c741d52161087750754858421c741d6216108775074c858421c741d3a1610871d075b6d4421dd41d6db510871d074c858421dd41d3a161087
noncomputable def c1318trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514696001327239) c1318trrl c1318trrr
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514601506572547) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289579580085294) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x85885b52114e84032115b6c015b6216148583a160c8586db50014e0003000050000c0000), (unpackWindows 9 3 6 0x1075f4077dd41d1d075075000741d4070001c0000), c1318t⟩
theorem c1318tlll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlll.values = true := by
  decide +kernel
theorem c1318tllr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tllr.values = true := by
  decide +kernel
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289515519678237) c1318tlll c1318tllr (by decide +kernel) c1318tlll_closed c1318tllr_closed
theorem c1318tlrl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlrl.values = true := by
  decide +kernel
theorem c1318tlrr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlrr.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289515519678325) c1318tlrl c1318tlrr (by decide +kernel) c1318tlrl_closed c1318tlrr_closed
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514696970379585) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trll.values = true := by
  decide +kernel
theorem c1318trlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trlr.values = true := by
  decide +kernel
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289515506261346) c1318trll c1318trlr (by decide +kernel) c1318trll_closed c1318trlr_closed
theorem c1318trrl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trrl.values = true := by
  decide +kernel
theorem c1318trrr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trrr.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514696001327239) c1318trrl c1318trrr (by decide +kernel) c1318trrl_closed c1318trrr_closed
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514601506572547) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289579580085294) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 4568751217
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26f9800a7d500000194e08ec9800a7d59be6000ea94003800abb19b260029f540002af02813b26000ea95f3480001800000000060193480001800000000ca066c98003aa5
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3aaf06173b26002997e6f9800048301d8055e70a6c98000483000e000d85d93600009aa64de00026a9f3a800050e01d8000143993a800050e0000055e079f3780009aa
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98587522) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e000280018000), (unpackWindows 9 3 5 0x4df39b26764df37b26f64d803b00038000), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98587522) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 4568759217
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d580000e0800000653829ba6000ea94003800abb93d580000e080002af0281ab0e000ea95d3480001800000000060187480001800000000ca04ee98003aa5
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaf07173ba60029d7d87a800060f74ea000183c003800371701dc055e70aac3800048301dc0001438000015781e74dc00026aa6e98000483
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98587522) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e000280018000), (unpackWindows 11 3 5 0xe9d587acdd33ba6e9b80774eac3d59561c0038000), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98587522) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 4568783217
noncomputable def c1321tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800adb100014dd0a04ecb8003ca5bb2e000f2940002b742810000000060197480001800000000ca040004f74281
noncomputable def c1321tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xecbbb74db13b2eadd36c6ecbab74db1000eedd36c6ecb8f33db1bb2e3cbb6c40038f33db13b2e3ccf6c4003ab74db1
noncomputable def c1321tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016715210161) c1321tlll c1321tllr
noncomputable def c1321tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7600799ddbb2f4dd36c4ecb800adc1bb2e002b704003d374db1000f3dd36c4ecbcf74db1bb2f3dd36c4ecbd374db1
noncomputable def c1321tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65d80002ea8000667ba1e0001ba6e879978000050e00000194e080006e8538201d80001438000015ba1e
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662800349) c1321tlrl c1321tlrr
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215784889777) c1321tll c1321tlr
noncomputable def c1321trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19766e9bbd201d999eef49976667bbd201d9ba6ef4807665dbbd265d801e5d38076015bbd265d8056ef4997665dbbd2
noncomputable def c1321trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800361701d9ba6e9799766e9ba5ebb2e000120c076667ba5e65d8056e97807665dba5e65d9976e979976667ba5e
noncomputable def c1321trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31676807774) c1321trll c1321trlr
noncomputable def c1321trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xecb8f3366fbb2e00299bcecb8f2e66fbb2e3cb99beecb8003867000eedd185c003cf74617000f4dd185cecb800a66f
noncomputable def c1321trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2f4dd19beecbcf7466f3b2f4dd19beecbbb7466f3b2eadd19beecbab7466f3b2eedd19bcecbcf7466f
noncomputable def c1321trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215738484335) c1321trrl c1321trrr
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 985089559) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662800826) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x374de67bcbb6056c03cd3749ee8edd15ba0f331e5c00280018000), (unpackWindows 6 3 5 0x2ecb9d9765d803b00038000), c1321t⟩
theorem c1321tlll_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlll.values = true := by
  decide +kernel
theorem c1321tllr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tllr.values = true := by
  decide +kernel
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016715210161) c1321tlll c1321tllr (by decide +kernel) c1321tlll_closed c1321tllr_closed
theorem c1321tlrl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlrl.values = true := by
  decide +kernel
theorem c1321tlrr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlrr.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662800349) c1321tlrl c1321tlrr (by decide +kernel) c1321tlrl_closed c1321tlrr_closed
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215784889777) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trll_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trll.values = true := by
  decide +kernel
theorem c1321trlr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trlr.values = true := by
  decide +kernel
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31676807774) c1321trll c1321trlr (by decide +kernel) c1321trll_closed c1321trlr_closed
theorem c1321trrl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trrl.values = true := by
  decide +kernel
theorem c1321trrr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trrr.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215738484335) c1321trrl c1321trrr (by decide +kernel) c1321trrl_closed c1321trrr_closed
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 985089559) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662800826) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 4568791217
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3aaf0bb13b26abc2ec4ec98eb0bb1000e002aec40038eb0bb19b263ac2ec400042f02813b26000ea9400000032810000000060193480001800000abc0a066c98003aa5
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e1781e64d800026a8000015781e01d80001439937000050e0001585e07a6c9800abb900000194e0a6c9c2f0bb1000f0bc2ec4ec9c2f0bb13b26002aee40005e05382
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665474886577) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1936561784e01d9785e139936015784e64d801d6138076015784e01d9585e1380765e179c264d9785e70807656179c201d8055e70993601579c264d9585e708076007584e
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec9c2f065f9b270bc197cec9aaf065f3b263ac197e6c98eb065f9b26abc197e6c980037573b26002997c003aaf06179b26000120c0038003617000f0bc185e6c9800a65f
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732581095502) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732482914754) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bd61702ae01d61782af01d6000280018000), (unpackWindows 6 3 5 0x26c99d9364d803b00038000), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665474886577) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732581095502) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732482914754) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 4568799217
noncomputable def c1323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x75dc01c3744fd70070dd175d801c3747aeb8003ca5000e002b6e40770070dd13bae000f2940002b72281bb0e000f295d7480001800000000060187480001800000000ca06eeb8003ca5
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbbae386faebaeb8e1beba000e386faeaeeb8e1beb2ebae386fac8eeb8e1beba75dc0002ea8077000050e0000056e4780000065382ef5c01c3745d7600003820001b914e08eeb8e1beb2
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3287529491921) c1323tll c1323tlr
noncomputable def c1323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb0e000120eeeb8000483bba8000e19aeca00038663ba8000e19baea0003866ef5c000ef08fd70003bc2bf5c000ef0afde8e1beba75fa386fae8fde8e1bebaef7a386fae8077015bbca
noncomputable def c1323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbf7a01c1dbfbde807076f75fa01c1dbceeb800a76f01fa01c1dbcfde807076fbf5c01e697dd770079a5f3f5c01e697dd760079a1f000e000dc5c003ab7271701dc01e697fbd70079a5f
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4048946202127) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33971879610) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xadab7200e000280018000), (unpackWindows 17 3 5 0x77bdbf7a7ef5d7e80fdebaf775ceebf7aebf5c7eb9d7700ee75d9761c0038000), c1323t⟩
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tll.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlr.values = true := by
  decide +kernel
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3287529491921) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trl.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trr.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4048946202127) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33971879610) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 4632655217
noncomputable def c1324tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ec86d5bac83b200016b82ec8155bac80021b56eb20ec86d5bac8bb20056eb20008155bac800000000600008015bac83b20056eb20ec8155bac8
noncomputable def c1324tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeadab6c4003800adb101fa02ab6c597e80aadb10000adc8a040002b7281d61d20000a0597480002810000000ca0597600b881d
noncomputable def c1324tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3214783044320) c1324tlll c1324tllr
noncomputable def c1324tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x197600b885d65d80000e080762b7285d65d8adca17407600b885d0000add5f040762b757c165faadab6c407600b57c165d802d5f059762b757c1
noncomputable def c1324tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65d80016ea8ecb8005c26bb2e00170999760000baa0000056e4780006d5b91e0001b914e080006eaf38201d8000143aec38005c26
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1324tlrl c1324tlrr
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34002611633) c1324tll c1324tlr
noncomputable def c1324trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76155bbca01d9b56ef28ecbeeafeb2bb2fbabfac8076015bbca3b2e5abfacaecb96afeb265d8556eea99766d5bbaa000e5abfac8003eeafeb2
noncomputable def c1324trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbf59b56d55afd6155b55601d9b56d558fd66d5b556bf58056d558076155b556bf580015558076015b5563f58056d558fd6155b556
noncomputable def c1324trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088237360470) c1324trll c1324trlr
noncomputable def c1324trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeadc985eecb8000483bb2e000185c00380036173b2fb56e5daecbed5b9763b2e556e5daecb955b976000fb56e5daec38000483
noncomputable def c1324trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb2eada99bcecb80aa66fbb2e02a99bcecbab6a66f65faadd58fcecb800a66f65fa02d58fc003ab7563f01faadd58feecb800a66f
noncomputable def c1324trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33957828159) c1324trrl c1324trrr
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 961919350) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749663726506) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdab6556c0adab75016aadc95b500aa001400140018000), (unpackWindows 9 3 5 0x32fd01fb765cecbb2ec01d9761c0038000), c1324t⟩
theorem c1324tlll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlll.values = true := by
  decide +kernel
theorem c1324tllr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tllr.values = true := by
  decide +kernel
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3214783044320) c1324tlll c1324tllr (by decide +kernel) c1324tlll_closed c1324tllr_closed
theorem c1324tlrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrl.values = true := by
  decide +kernel
theorem c1324tlrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrr.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1324tlrl c1324tlrr (by decide +kernel) c1324tlrl_closed c1324tlrr_closed
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34002611633) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trll.values = true := by
  decide +kernel
theorem c1324trlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trlr.values = true := by
  decide +kernel
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088237360470) c1324trll c1324trlr (by decide +kernel) c1324trll_closed c1324trlr_closed
theorem c1324trrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrl.values = true := by
  decide +kernel
theorem c1324trrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrr.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33957828159) c1324trrl c1324trrr (by decide +kernel) c1324trrl_closed c1324trrr_closed
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 961919350) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749663726506) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 4632775217
noncomputable def c1325tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b2b1cc72e2acac731cb83b2b1cc72c2acac731cb0abab1cc72c2aca96d1cb0abaa5b472c000396d1cb00000000060000047311803b2a5b472c0003c731cb0
noncomputable def c1325tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf98ab6c4003ab72db1000168e6274000663989d000e002b6c40004b72281655802da274000662328165520000a0400000032810000adc8a05d5600b689d
noncomputable def c1325tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1680540172929) c1325tlll c1325tllr
noncomputable def c1325tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b2b2dcb6e6acacb72db9ab2b68ab6e4ecae62adb9ab2b98ab6e6acacb72db1abab2dcb6c4003cb72db1ab2aadcb6c6aeaab72db13b2b2dcb6c4ecada2adb9
noncomputable def c1325tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x195766398d575580000e0807666398d5655998e6355d5666398d5655968e6355d565a398d5655802da355d5600b68d501d968e63559575a398d5
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31676131541) c1325tlrl c1325tlrr
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016476413361) c1325tll c1325tlr
noncomputable def c1325trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x65580002aa995616d1aaaab0e0016c98eca8005b26ab2a0016c98000015b91e0001156e478076000050e00011194e080006e4538201d91cc54380006e5b91e
noncomputable def c1325trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x766e5b9566559b96e558076455b9566559156e559d56455b9566559156eb280766e5baca01d8056eb29956015baca01d9156eb299566e5baca
noncomputable def c1325trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741147019946) c1325trll c1325trlr
noncomputable def c1325trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf2dc985eaca80b6747000e000d85c003e623617000eadc985eac38000483ab2a000120d95716d1566655db96e5599570005ada655d1cc559aaea8000617
noncomputable def c1325trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xecacb7266fab2b2dc99beacae62a66f3b2aadc99beacaab7266f3b2b68a99beacada2a66fab2b98e5d1ceca800a66fab2a00299bcecae62a66f
noncomputable def c1325trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2940670809927) c1325trrl c1325trrr
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016065993046) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6e5b8ab6056f31cda39016d2dc95b947312da398aad15000a000b988c0018000), (unpackWindows 10 3 5 0x2aead5953b2acab9d5632ac01d9561c0038000), c1325t⟩
theorem c1325tlll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlll.values = true := by
  decide +kernel
theorem c1325tllr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tllr.values = true := by
  decide +kernel
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1680540172929) c1325tlll c1325tllr (by decide +kernel) c1325tlll_closed c1325tllr_closed
theorem c1325tlrl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlrl.values = true := by
  decide +kernel
theorem c1325tlrr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlrr.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31676131541) c1325tlrl c1325tlrr (by decide +kernel) c1325tlrl_closed c1325tlrr_closed
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016476413361) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trll.values = true := by
  decide +kernel
theorem c1325trlr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trlr.values = true := by
  decide +kernel
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741147019946) c1325trll c1325trlr (by decide +kernel) c1325trll_closed c1325trlr_closed
theorem c1325trrl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trrl.values = true := by
  decide +kernel
theorem c1325trrr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trrr.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2940670809927) c1325trrl c1325trrr (by decide +kernel) c1325trrl_closed c1325trrr_closed
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016065993046) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 4696647217
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76000050e64520000e08000006538200013714e08003800a9b10000000060000000032810000a9b8a052748000382
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b22002993c0038003617000ea9b985e2938000483645800022a807601538ba3a4e000120e2c88000483
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1390366) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15354dc00280018000), (unpackWindows 10 3 5 0x22c89d91645803b1914a4e98a4e749c0038000), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1390366) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 4760647217
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54dc780004dc538201d80001438003800a9b10000000060000000032810000a9b8a040000065382
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b22002993c0038003617000ea9b985d914800048301d8054e2e929480004838a52000120e2c88000483
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723892500650) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15354dc00280018000), (unpackWindows 9 3 5 0x45913b22c8b007632298a5294a40038000), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723892500650) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 4888647237
noncomputable def c1328tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c2eadd37040005374281000e002b706f07800adc185e0002657000000032810000000060212c0000180bc2400030900002b74281
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ba1e0001ba14e08078000050e83e0000143af0900036e1000f4dd3704f0bd374dc1bc2f4dd37040000065382
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232947981761) c1328tll c1328tlr
noncomputable def c1328trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc2e000120e1786e9bbd201e1ba6e97a1786e9ba5e01e0056ef4a178015bbd285e00002eaa178015ba3e85e001b5f280786e9bbd2
noncomputable def c1328trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f0bd37486f3c2eadd21bef0bab7486f3c2f4dd21bcf0b800a86f000eadd205c003d374817bc1e000e0def0b800a86f
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538455) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115980830) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ba6c0add37456e800280018000), (unpackWindows 8 3 5 0xbc2e785ef0942f001e1783c0038000), c1328t⟩
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tll.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tlr.values = true := by
  decide +kernel
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232947981761) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trl.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trr.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538455) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115980830) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 4888647277
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdba00002c98000015991eaba00002c980006645382dedc0059b04000006538201dc0001439d5700166c10000acc8a04003800acb9dedc00261500000000180755c0026152bb700098540000000ca06bb700166c1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xeea800a767aef60059cdf7bd8016737000eacc9c5f6ea8000483000e000dc5dd5d8016737dedc0002b680770159acaaedc0002b6abbd82cddba3baa0b376e9d5d82cddbadef60b376eaaea8000483
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218712746) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xac8016566400280018000), (unpackWindows 10 3 5 0x37bdd77b757677577b7576e755c03b80038000), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218712746) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 4888647297
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6538200017814e08003800abb163a80000e0a8ea000038264d80025d300000003281000000006018ea000971ca3a80025c700002af0281
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b26002997c003aaf06179b1c000289dd470000a27750e000120e6c980004830000055e07993600009aa01d8055e7080038003617
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675385102) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e000280018000), (unpackWindows 9 3 5 0x51d463a8764dd474d8e64d803b00038000), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675385102) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 4888647357
noncomputable def c1331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333310fcc403310f0c73c310ccc4cfcc0c0c4cccc000c0c0cc30f333031
noncomputable def c1331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00e33038c3f2333c803f233fc8cf32303c8cc32003c4c03230cc80cf2
noncomputable def c1331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1331tll c1331tlr
noncomputable def c1331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f3cf3cf3333cc0cf3c33cfcccccce30f38c0ce33c3800ce03338cfce
noncomputable def c1331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3ccf0c33f30cfcf33f330f0fc3f3c0fcffcf300f0cc3f3f0f
noncomputable def c1331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1331trl c1331trr
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1331t⟩
theorem c1331tll_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tll.values = true := by
  decide +kernel
theorem c1331tlr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tlr.values = true := by
  decide +kernel
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1331tll c1331tlr (by decide +kernel) c1331tll_closed c1331tlr_closed
theorem c1331trl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331trl.values = true := by
  decide +kernel
theorem c1331trr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331trr.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1331trl c1331trr (by decide +kernel) c1331trl_closed c1331trr_closed
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
