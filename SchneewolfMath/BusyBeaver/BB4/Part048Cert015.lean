import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1449M : Machine 4 := unpackMachine4 1289268687
noncomputable def c1449tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f3b80004202ce0043e752f3800004202cee000108213b8000420000afab6670b380000420000000004000028000408000a04366721380000420
noncomputable def c1449tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f3bbeaf9d400000008a06f383eaf9d42ceefabe75213bbeaf9d4bcee043e750b383eaf9d4bce0043e750b3b810f9d484ee043e7521383eaf9d4
noncomputable def c1449tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282776230356) c1449tlll c1449tllr
noncomputable def c1449tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x277521f57b5015557d5ed677500087b5015487d5ed670521f57b5000157d5a5405500087b50001569ca040000008695000087d5a5670500087b5
noncomputable def c1449tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2779d5f5bc101660021b76779a1f5bc1016757d6f06709d5f5bc19de60022f04059a1f5bc19dd557d5ed40598008bc19c260022f06709a1f5bc1
noncomputable def c1449tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681491904437) c1449tlrl c1449tlrr
noncomputable def c1449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35287681) c1449tll c1449tlr
noncomputable def c1449trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2810faaa2ce0043eaaa779d5f56dd00000434e080003ead3829de687d5b74059d5f56dd9de60021b74059a1f56dd9c2687d5b76709d5f56dd
noncomputable def c1449trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x213bbeafaaabceefabeaaa1383eafaaabce0fabeaa8b3bbeafaaabcee043eaa8002beafaaabce0043eaa8b3b810faaa84ee043eaa8b383eafaaa
noncomputable def c1449trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282776230570) c1449trll c1449trlr
noncomputable def c1449trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f383ead54e2ceefab5538002bead54e2ce0fab553a1383ead54e2cee043553a13b810d54e2ce0043553a138010d54ebce0043553af3b810d54e
noncomputable def c1449trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9de757d60fe709a1f583f9de687d60fe709d5f583f016757d60de709800883fbceefab55380598008837016687d60de779800883f
noncomputable def c1449trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2283780363598) c1449trrl c1449trrr
noncomputable def c1449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672191822) c1449trl c1449trr
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682609764061) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea87d5f57810f7d5a04340040000), (unpackWindows 11 3 5 0x179de13b96779de7384c059de7084e059c00028000), c1449t⟩
theorem c1449tlll_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlll.values = true := by
  decide +kernel
theorem c1449tllr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tllr.values = true := by
  decide +kernel
theorem c1449tll_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282776230356) c1449tlll c1449tllr (by decide +kernel) c1449tlll_closed c1449tllr_closed
theorem c1449tlrl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlrl.values = true := by
  decide +kernel
theorem c1449tlrr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlrr.values = true := by
  decide +kernel
theorem c1449tlr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681491904437) c1449tlrl c1449tlrr (by decide +kernel) c1449tlrl_closed c1449tlrr_closed
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35287681) c1449tll c1449tlr (by decide +kernel) c1449tll_closed c1449tlr_closed
theorem c1449trll_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trll.values = true := by
  decide +kernel
theorem c1449trlr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trlr.values = true := by
  decide +kernel
theorem c1449trl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282776230570) c1449trll c1449trlr (by decide +kernel) c1449trll_closed c1449trlr_closed
theorem c1449trrl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trrl.values = true := by
  decide +kernel
theorem c1449trrr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trrr.values = true := by
  decide +kernel
theorem c1449trr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2283780363598) c1449trrl c1449trrr (by decide +kernel) c1449trrl_closed c1449trrr_closed
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672191822) c1449trl c1449trr (by decide +kernel) c1449trl_closed c1449trr_closed
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682609764061) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 1295668687
noncomputable def c1450tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b1700004202aaa0001082aa700004202c5c0001081d170000420000ad9b6270aa70000420000000004000028000408000a0436271ca70000420
noncomputable def c1450tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b17010d8cc2aaa0436332aa7010d8cc2c5c0436331d17010d8ccac6a0001080aa7010d8ccaaaa0001080b1a8000420746a0001081ca7010d8cc
noncomputable def c1450tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969913594912) c1450tllll c1450tlllr
noncomputable def c1450tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b17366d8cc2aaad9b6332aa7366d8cc2c5cd9b6331d17366d8ccac6a0436330aa7366d8ccaaaa0436330b1a810d8cc746a0436331ca7366d8cc
noncomputable def c1450tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4db369501540022ae40004da728100000021a5400021b3695ac6ad9b63300000002281aaaad9b6330b1ab66d8cc746ad9b633000021a7281
noncomputable def c1450tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969970665676) c1450tllrl c1450tllrr
noncomputable def c1450tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969914697932) c1450tlll c1450tllr
noncomputable def c1450tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e521b3ab98b9486ceae55588008ab98d620022ae405521b3ab901620022ae54e88008ab98b940022ae55550008ab98d540022ae62e88008ab9
noncomputable def c1450tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15554db3ab98d5536ceae40554db3ab9539536ceae62e54db3ab98ba286ceae5558a1b3ab98d5486ceae4058a1b3ab953a286ceae6358a1b3ab9
noncomputable def c1450tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465961364153) c1450tlrll c1450tlrlr
noncomputable def c1450tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5880086d553a20021b562e500086d555540021b5635500086d58d6336ceae405500086d553a336ceae62e8cdb3ab9556336ceae54e500086d5
noncomputable def c1450tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22e8a1b36d5556286cdb5635521b36d5016286cdb554e8a1b36d5539486cdb562e521b36d555620021b5635880086d5015486cdb5555521b36d5
noncomputable def c1450tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2398873487061) c1450tlrrl c1450tlrrr
noncomputable def c1450tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23838014137) c1450tlrl c1450tlrr
noncomputable def c1450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861289657) c1450tll c1450tlr
noncomputable def c1450trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2358cdb36d500000434e094e8cdb36d58ba336cdb55558cdb36d5555536cdb563554db36d5015536cdb554e54db36d58b9536cdb54058cdb36d5
noncomputable def c1450trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aaa810d9aa2c6a04366aab17010d9aa2aaa04366a9caa810d9aaaa9c04366a8b17010d9aa000a04366a8aa7010d9aa729c04366a9d17010d9aa
noncomputable def c1450trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57070466) c1450trlll c1450trllr
noncomputable def c1450trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1caab66d9aaaaaad9b66a9d17366d9aaac5cd9b66a8aaab66d9aa729cd9b66aaaa7366d9aaac6a04366a8002b66d9aa2a9cd9b66a8b17366d9aa
noncomputable def c1450trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaa810d54672aa0435518b17010d546745c043551ab17010d5462a9c0435519ca7010d546746ad9b66aab1ab66d9aa000a043551aaa7010d546
noncomputable def c1450trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763084855722) c1450trlrl c1450trlrr
noncomputable def c1450trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999979469226) c1450trll c1450trlr
noncomputable def c1450trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b17366d5462aaad9b551aaa7366d5462c5cd9b5519d17366d546000ad9b5518aa7366d5462c6a0435519d1a810d546ac6a0435519ca7366d546
noncomputable def c1450trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58800873753a20021cde2e5000873755540021cde3550008737ac6ad9b55180550008737aaaad9b5518b1ab66d546746ad9b55194e50008737
noncomputable def c1450trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969970664774) c1450trrll c1450trrlr
noncomputable def c1450trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22e8a1b3737556286cdcde35521b3737016286cdcdd4e8a1b3737539486cdcde2e521b373755620021cde3588008737015486cdcdd55521b3737
noncomputable def c1450trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d6336cdcdd4e8cdb37378ba336cdcdd558cdb3737555536cdcde3554db3737015536cdcdd4e54db37378b9536cdcdc058cdb3737
noncomputable def c1450trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428973561655) c1450trrrl c1450trrrr
noncomputable def c1450trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2398873487159) c1450trrl c1450trrr
noncomputable def c1450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931987371334) c1450trl c1450trr
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428973561557) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9a1b36cda04340040000), (unpackWindows 24 3 5 0xac6ae8d4b1ad55572aa5556358aab18ba2a744058d62e745c58baaa7394e2a9d1aa955545ca539402a80028000), c1450t⟩
theorem c1450tllll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tllll.values = true := by
  decide +kernel
theorem c1450tlllr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlllr.values = true := by
  decide +kernel
theorem c1450tlll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969913594912) c1450tllll c1450tlllr (by decide +kernel) c1450tllll_closed c1450tlllr_closed
theorem c1450tllrl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tllrl.values = true := by
  decide +kernel
theorem c1450tllrr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tllrr.values = true := by
  decide +kernel
theorem c1450tllr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969970665676) c1450tllrl c1450tllrr (by decide +kernel) c1450tllrl_closed c1450tllrr_closed
theorem c1450tll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969914697932) c1450tlll c1450tllr (by decide +kernel) c1450tlll_closed c1450tllr_closed
theorem c1450tlrll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlrll.values = true := by
  decide +kernel
theorem c1450tlrlr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlrlr.values = true := by
  decide +kernel
theorem c1450tlrl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465961364153) c1450tlrll c1450tlrlr (by decide +kernel) c1450tlrll_closed c1450tlrlr_closed
theorem c1450tlrrl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlrrl.values = true := by
  decide +kernel
theorem c1450tlrrr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlrrr.values = true := by
  decide +kernel
theorem c1450tlrr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2398873487061) c1450tlrrl c1450tlrrr (by decide +kernel) c1450tlrrl_closed c1450tlrrr_closed
theorem c1450tlr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23838014137) c1450tlrl c1450tlrr (by decide +kernel) c1450tlrl_closed c1450tlrr_closed
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861289657) c1450tll c1450tlr (by decide +kernel) c1450tll_closed c1450tlr_closed
theorem c1450trlll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trlll.values = true := by
  decide +kernel
theorem c1450trllr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trllr.values = true := by
  decide +kernel
theorem c1450trll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57070466) c1450trlll c1450trllr (by decide +kernel) c1450trlll_closed c1450trllr_closed
theorem c1450trlrl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trlrl.values = true := by
  decide +kernel
theorem c1450trlrr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trlrr.values = true := by
  decide +kernel
theorem c1450trlr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763084855722) c1450trlrl c1450trlrr (by decide +kernel) c1450trlrl_closed c1450trlrr_closed
theorem c1450trl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999979469226) c1450trll c1450trlr (by decide +kernel) c1450trll_closed c1450trlr_closed
theorem c1450trrll_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trrll.values = true := by
  decide +kernel
theorem c1450trrlr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trrlr.values = true := by
  decide +kernel
theorem c1450trrl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969970664774) c1450trrll c1450trrlr (by decide +kernel) c1450trrll_closed c1450trrlr_closed
theorem c1450trrrl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trrrl.values = true := by
  decide +kernel
theorem c1450trrrr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trrrr.values = true := by
  decide +kernel
theorem c1450trrr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428973561655) c1450trrrl c1450trrrr (by decide +kernel) c1450trrrl_closed c1450trrrr_closed
theorem c1450trr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2398873487159) c1450trrl c1450trrr (by decide +kernel) c1450trrl_closed c1450trrr_closed
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931987371334) c1450trl c1450trr (by decide +kernel) c1450trl_closed c1450trr_closed
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428973561557) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 1305268687
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33130c7c3133f0cc0f300031fc033003c00c000003000f0030c0
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f33380f2033bcce3cf7c3d0cf403dfcc43f130f7f3d
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1311668687
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x310c3f03cfc0f3000cc0f3303fcc00c30000c0f0300300000003c000fc003f0c0
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cf30f0f3380cf20c338f00f3ccf4f03d00cf403f100cc4f331000f400f2
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 1321268687
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000cfc
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f80f200f4c3df0f40fe
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 1324468687
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0c43f100f4cfc00c4c000003000f000c31
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0ff3f83fe3ffbc3e03f80f2f3f7c3230f8cfe
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 1327668687
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c31f0c7c0000030003000cfc
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe303c0fe30f7c3d03c8cfe
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 1337268687
noncomputable def c1456tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3a80004202c5c04366b2b3700004202c6a0001081d3a8000420000ad5b6270b170000420000000004000028000408000a0436271d370000420
noncomputable def c1456tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xacead5b66b2b37356d9ac2c6ad5b66b1d3ab56d9acacea04366b0b17356d9acacdc04366b0b1a810d9ac74ea04366b1d37356d9ac
noncomputable def c1456tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007629879724) c1456tlll c1456tllr
noncomputable def c1456tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d660022ae62e98008ab99ba60022ae63598008ab9000086ada540002dab6950000869ca040002da728100000021a540588008ab9
noncomputable def c1456tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1620021b566e9adabab98d66b6aeae6759adabab99d6686aeae4058adabab98ba686aeae66e9a1abab98d6686aeae62e9adabab9
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23791844025) c1456tlrl c1456tlrr
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1456tll c1456tlr
noncomputable def c1456trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22e9adab6d59ba6b6adb56359a1ab6d59d6686adb54058adab6d5016286adb562e9a1ab6d59ba60021b5635980086d59d660021b566e9a1ab6d5
noncomputable def c1456trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x74ea0435739d37010d5ceacdc0435738b1a810d5ce000a0435718002b56d5c69d66b6adb54000010d3820000d5b4e08b17010d5ce
noncomputable def c1456trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429254547157) c1456trll c1456trlr
noncomputable def c1456trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d660021cdc05880087378ba60021cde6e980087372c6ad5b5739d3ab56d5ce2c5cd5b5739d37356d5ceacdcd5b573ab3ab56d5ce
noncomputable def c1456trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d66b6adcde2e9adab7379ba6b6adcde359adab7378d6686adcde759a1ab737016286adcde2e9a1ab7379ba686adcdc058adab737
noncomputable def c1456trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704084600631) c1456trrl c1456trrr
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970642077134) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2399141922517) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab6810d5b5686ac0040000), (unpackWindows 13 3 5 0x567574ea58d6759c6b39ba7174c058d66e74dc58b80028000), c1456t⟩
theorem c1456tlll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlll.values = true := by
  decide +kernel
theorem c1456tllr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tllr.values = true := by
  decide +kernel
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007629879724) c1456tlll c1456tllr (by decide +kernel) c1456tlll_closed c1456tllr_closed
theorem c1456tlrl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlrl.values = true := by
  decide +kernel
theorem c1456tlrr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlrr.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23791844025) c1456tlrl c1456tlrr (by decide +kernel) c1456tlrl_closed c1456tlrr_closed
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trll.values = true := by
  decide +kernel
theorem c1456trlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trlr.values = true := by
  decide +kernel
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429254547157) c1456trll c1456trlr (by decide +kernel) c1456trll_closed c1456trlr_closed
theorem c1456trrl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trrl.values = true := by
  decide +kernel
theorem c1456trrr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trrr.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704084600631) c1456trrl c1456trrr (by decide +kernel) c1456trrl_closed c1456trrr_closed
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970642077134) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2399141922517) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 1340468687
noncomputable def c1457tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71b500000208055d40000082061b5000002080000584b4571c000000000080000050000080800014020f5c7000053cd4571c
noncomputable def c1457tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x15770f3614cb184d83cd8532c71360f3614cb1c4d884b8532c61b7c00002081c6df000008206136212e14cb055dc84b8532c
noncomputable def c1457tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94416266070048) c1457tlll c1457tllr
noncomputable def c1457tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6136212e12d3400003511c5010000000083c54000020f1c50171360020f6cd055dc0083db34000000002140400002d11c501
noncomputable def c1457tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1612e12d75361b00021f515dc6c00087d4455dc3cd84b4d1577212e12d3584d83cd84b4d71360f3612d34015700021f51
noncomputable def c1457tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497909195361101) c1457tlrl c1457tlrr
noncomputable def c1457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427538233154356) c1457tll c1457tlr
noncomputable def c1457trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xd84b445800003cd4470200000b84b445800000083c7020055c00083df5361b00020f7d5dc6c00083df4000084b44702
noncomputable def c1457trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61360020f35b9361320f361625dc4c83cd858936133612e16200014020f357936132e12e1625dc4cb84b858977133612e162
noncomputable def c1457trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 552816918) c1457trll c1457trlr
noncomputable def c1457trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5dc4c83cd621d77133612d8874d84c83cd621d77132e12d8870055c83cd711d36132e12d8874d84cd84b621c01572e12dc474d86c000850fd771b0002143f0055c83cd85c855dc0083cd6e0055cb84b85c801573612e1720055c000850fc01573612dc47
noncomputable def c1457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497906977328494) c1457trl c1457trr
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22495644509) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x3cd8612e13cd4612d10083c83cd3612cb84b000200000), (unpackWindows 10 3 6 0x15771771b4d86dc4d86136001575dc4d3613000140000), c1457t⟩
theorem c1457tlll_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tlll.values = true := by
  decide +kernel
theorem c1457tllr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tllr.values = true := by
  decide +kernel
theorem c1457tll_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94416266070048) c1457tlll c1457tllr (by decide +kernel) c1457tlll_closed c1457tllr_closed
theorem c1457tlrl_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tlrl.values = true := by
  decide +kernel
theorem c1457tlrr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tlrr.values = true := by
  decide +kernel
theorem c1457tlr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497909195361101) c1457tlrl c1457tlrr (by decide +kernel) c1457tlrl_closed c1457tlrr_closed
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427538233154356) c1457tll c1457tlr (by decide +kernel) c1457tll_closed c1457tlr_closed
theorem c1457trll_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457trll.values = true := by
  decide +kernel
theorem c1457trlr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457trlr.values = true := by
  decide +kernel
theorem c1457trl_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 552816918) c1457trll c1457trlr (by decide +kernel) c1457trll_closed c1457trlr_closed
theorem c1457trr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457trr.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497906977328494) c1457trl c1457trr (by decide +kernel) c1457trl_closed c1457trr_closed
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22495644509) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 2566068687
noncomputable def c1458tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03fccff0ffcc3f0cfc0000c0003f3cfc
noncomputable def c1458tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f703dc3f4ff1c0c43f1cfc7ff1
noncomputable def c1458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1458tll c1458tlr
noncomputable def c1458trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf23ff7ffd03cbcf2
noncomputable def c1458trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0fcf38fceff3bc0f
noncomputable def c1458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1458trl c1458trr
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1458t⟩
theorem c1458tll_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tll.values = true := by
  decide +kernel
theorem c1458tlr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tlr.values = true := by
  decide +kernel
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1458tll c1458tlr (by decide +kernel) c1458tll_closed c1458tlr_closed
theorem c1458trl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458trl.values = true := by
  decide +kernel
theorem c1458trr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458trr.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1458trl c1458trr (by decide +kernel) c1458trl_closed c1458trr_closed
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 2569268687
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ffc00c7cfc0000c0033f0ffc
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f403dcfc4ff1ffc703d
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f23ff7ffd03c8cf2
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cfceffc83cecf3bfce
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 2575668687
noncomputable def c1460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff0031c0c7cfc0000c0033f0ffc
noncomputable def c1460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff703d3fc7ff100f40fd
noncomputable def c1460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1460tll c1460tlr
noncomputable def c1460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c1460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cfcf3c0cf3f3bfcef03f0cf
noncomputable def c1460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1460trl c1460trr
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1460t⟩
theorem c1460tll_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tll.values = true := by
  decide +kernel
theorem c1460tlr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tlr.values = true := by
  decide +kernel
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1460tll c1460tlr (by decide +kernel) c1460tll_closed c1460tlr_closed
theorem c1460trl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trl.values = true := by
  decide +kernel
theorem c1460trr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trr.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1460trl c1460trr (by decide +kernel) c1460trl_closed c1460trr_closed
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 2582068687
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x87950000d821e540003602281ac96fcb6d0000000022810000879ca04002e5b0408000a043ea7000065b010000000000402b258000100000a0001020002c10fa9c
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a00224fc05ab60893f0000fcb605805a804fcca016adb3f328002d9f96d50000043ce08b5965b67ad2d6596c1684b5900027ad000a27e5b54000410f382
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779805001121) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x59f913f396db2d836cf821e043c027bf2d6c1000200010000), (unpackWindows 4 3 5 0x16a5ac80028000), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779805001121) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 2598068687
noncomputable def c1462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ffc00c7cfc0000c0033f0ffc
noncomputable def c1462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc703d
noncomputable def c1462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1462tll c1462tlr
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefff8ff20fcb3f233cbffd03cb0f2f3cbff2
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1462t⟩
theorem c1462tll_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tll.values = true := by
  decide +kernel
theorem c1462tlr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tlr.values = true := by
  decide +kernel
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1462tll c1462tlr (by decide +kernel) c1462tll_closed c1462tlr_closed
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 2601268687
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff0031c0c7cfc0000c0033f0ffc
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f703d3fc7ff100f70fd
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f23ff7ffd03c8cf2
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cffeffc83fecffbffe
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 2604468687
noncomputable def c1464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4031c0c43f1f3f0ffc0000c0033f3ffc
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdffc403dc0f4cfd
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1464tll c1464tlr
noncomputable def c1464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2f0c80f2c3cbcf2
noncomputable def c1464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffffbc0ff33f3fe33fbcfe0ff8ffe
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1464t⟩
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tll.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tlr.values = true := by
  decide +kernel
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464trl.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464trr.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 2607668687
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff0031c0c7cfc0000c0033f0ffc
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff703d3fc7ff100f70fd
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fcff8ffefff8ccf
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 2614068687
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f03cfc0ff00ffc00c3f033c03cf03300000000300000f000fc0
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf7cf3df3fc4003df00f40f3100fc40031ccff33ffcf00c7c3f1
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c80cf20fff73ffd003c833fdccff7ccfdcfcf7c0fdf0ff7cffd
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3fc3cf0cf3f33c0ffef3ff80cfe3cfc8fff2f33f8f00f
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 2617268687
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ffc00c7cfc0000c0033f0ffc
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc703d
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1467tll c1467tlr
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefff8ff20fcb3f233cbffd03cb0f2f3cbff2
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 2620468687
noncomputable def c1468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ffc00c7cfc0000c0033f0ffc
noncomputable def c1468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc703d
noncomputable def c1468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1468tll c1468tlr
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefff8ff20fcb3f233cbffd03cb0f2f3cbff2
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468tll_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tll.values = true := by
  decide +kernel
theorem c1468tlr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tlr.values = true := by
  decide +kernel
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1468tll c1468tlr (by decide +kernel) c1468tll_closed c1468tlr_closed
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 4034868687
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03f0320fc403d03c803133c7c3c0000c0033f3cf1
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 4098868687
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f1f0fc7f0f1c00c4f0f100fc730fcfc3f3f03c0000030000c3f00031
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03fc0030000f0003fc00c00f2c03cb003dfcfc4003df00cbc0f2
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 4226868687
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0fc0c83f100f40f233c4cfc00c4c3c0000c00f0f3cf1
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 4418868687
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f03c803dc0cbc03f3c403133c7c3c0000c0033f03f1
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 4738868687
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03f0320fc403d03c803133c7c3c0000c0033f3cf1
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 4866868687
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0fc0c83f100f40f233c7cfc00c7c3c0000c0033f3cf1
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 5250868687
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc7003100fc703f1cc3f3f0fc0000030000c3f00031
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ff03cbc0033c03c00f2fcfc4003dc00f700f2
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 5314868687
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1000c7c0f13c3c7f03c000003000cc0f030fc
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03cf003fc00c00f2000f70032f00cbc003
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 7874868687
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0fc0c83f100f40f233c4cfc00c4c3c0000c00f0f3cf1
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 7938868687
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc7c3f1c00c7f0fc000c403f10c3f0f03cfc0f0303c000003000cc0f330fc
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf003c000fc003fc00f00f2f03cb003dfcfc4003d003c80003
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 8258868687
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c0f2300c00f0fc4cfc00c403c0000c0030f003d
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 8898868687
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d03c803133f0ffc0fc4c3c0cf03000000c003c00f3c
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 8969268687
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3d03c80ce00c43f10000c0033f003d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 8975668687
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03cc3d03c80ce00c43f10000c0033f003d
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 8982068687
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c0f200f4c3d0338cfc00c43000000c003c003f1
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 8985268687
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f033bc0f0cf403d30f40f20cc4cfc00c4f000000c0033003f1
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 9001268687
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3d03c80fe00c43f10000c0033f003d
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 9004468687
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd00c43f10000c0033f003d
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 9007668687
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3d03c80fe00c43f10000c0033f003d
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 9014068687
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4cfc3ff003133003c00000c003c00fc0
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf3cf40f200f4c3d0cf40fe
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 9017268687
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3d03c80fe00c43f10000c0033f003d
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 9020468687
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4cfc0000c003c00ffc
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0fe3cf40f20fcbc0f
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 10249268687
noncomputable def c1491tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400021a7281aaaa0436330aaab66d8ccaaaad9b6330aaa8000420aaaa0001080002810d89c000000004000028000408000ad9b6270aaa810d8cc
noncomputable def c1491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500086d555540021b5555521b3ab9015536ceae55554db3ab901540022ae55550008ab900000021a5400021b3695000136cda5405521b3ab9
noncomputable def c1491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81425025) c1491tll c1491tlr
noncomputable def c1491trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaab66d9aaaaaad9b66a8aaa810d9aaaaaa04366a8002b66d9aa00000434e08000366d382555486cdb540554db36d5555536cdb54002810d9aa
noncomputable def c1491trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58cdb3737556336cdcdd5588008737016286cdcdd558a1b37372aaad9b951aaaab66e5462aaa043951aaaa810e546000ad9b95180588008737
noncomputable def c1491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672195910) c1491trl c1491trr
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22852351701) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9a1b36cda04340040000), (unpackWindows 6 3 5 0x2aaa9555555402a80028000), c1491t⟩
theorem c1491tll_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tll.values = true := by
  decide +kernel
theorem c1491tlr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tlr.values = true := by
  decide +kernel
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81425025) c1491tll c1491tlr (by decide +kernel) c1491tll_closed c1491tlr_closed
theorem c1491trl_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491trl.values = true := by
  decide +kernel
theorem c1491trr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491trr.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672195910) c1491trl c1491trr (by decide +kernel) c1491trl_closed c1491trr_closed
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22852351701) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 10265268687
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f40f230380310000c0033f03f1
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 10281268687
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c310fc4cfc0000c00f000031
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3fbc3ef0f40f230f80fe
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 10284468687
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200f4cfdf3f40310000c0033f03f1
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbcfe30fbc3e33f83fe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 10294068687
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f0cfc00c40c00000c003c00cc0
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3c03e00f433d03c8c3e
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 10297268687
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4cfc0000c003c00ffc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cf3e03c83f230fbc0f
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 10300468687
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc4cfc0000c003c00ffc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c0fe0fc8c3e3cfbc0f
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 11586868687
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f2000c00f00c43f10000c0033f003d
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 11650868687
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f2000c00f00c43f10000c0033f003d
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 11714868687
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c7c3c0000c0030f0cfc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303c0f200f4032c0c8003
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 11906868687
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f2000c00f00c43f10000c0033f003d
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 11970868687
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f2000c00f00c43f10000c0033f003d
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 12226868687
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f200cc00f00c43f10000c0033f003d
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 12354868687
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f100f40fd33f0ffc0000c003c00031
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f03c83f200cfc0f
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 12546868687
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4cfc00c40c00000c003c00cc0
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03c03300f433d03c800f
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 12674868687
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f200cc00f00c43f10000c0033f003d
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 14089268687
noncomputable def c1507tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400021a72818ce2043e750b38beaf9d48ce2fabe750b3880004208ce20001080002810d99c000000004000028000408000afab6670b38810f9d4
noncomputable def c1507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500087dd9c540021f76719a1f5bc5016757d6f16719d5f5bc501660022f167198008bc500000021a5400021f5695000157d5a54059a1f5bc5
noncomputable def c1507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89813633) c1507tll c1507tlr
noncomputable def c1507trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb38beafaaa8ce2fabeaa8b38810faaa8ce2043eaa8002beafaaa00000434e080003ead3829c5487d5f7405555f57dd9c5557d5f74002810faaa
noncomputable def c1507trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2719a1f58bf9c6757d62fc059a1f58b7016757d62de71980088bf2ce2fadd53a338beb754e2ce2045d53a338811754e000afadd53805980088b7
noncomputable def c1507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672232782) c1507trl c1507trr
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22852622301) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea87d5f57810f7d5a04340040000), (unpackWindows 6 3 5 0x271980b38ce259c40028000), c1507t⟩
theorem c1507tll_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tll.values = true := by
  decide +kernel
theorem c1507tlr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tlr.values = true := by
  decide +kernel
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89813633) c1507tll c1507tlr (by decide +kernel) c1507tll_closed c1507tlr_closed
theorem c1507trl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507trl.values = true := by
  decide +kernel
theorem c1507trr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507trr.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672232782) c1507trl c1507trr (by decide +kernel) c1507trl_closed c1507trr_closed
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22852622301) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
