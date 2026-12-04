import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1060M : Machine 4 := unpackMachine4 1336788687
noncomputable def c1060tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb37010d9ac74dc04366b2b3a80004202cea0001081d3a800042001dc04366b1d370000420acdc000108007700004200000000040000280004082cdc000108007a8000420
noncomputable def c1060tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b3ab56d9ac000a0436710b3ab56d9acacdcd5b66b007ab56d9ac74ead5b66b0077356d9ac2cdcd5b66b1d3a810d9ac01ea04366b0b3a810d9acacea04366b1d37356d9ac
noncomputable def c1060tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2969702554028) c1060tlll c1060tllr
noncomputable def c1060tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27598008ab9000e86aeae66e98008ab901660022ae4ee98008ab93d660022ae400021ab6950000b6ada540002db128100000008a0400021b128100000021a540038008ab9
noncomputable def c1060tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5980086d53ba60021b56759adabab99ba6b6aeae4f59adabab9000e0021b54003adabab90166b6aeae4f59a1abab93ba686aeae66e9a1abab99d6686aeae4ee9adabab9
noncomputable def c1060tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24060279481) c1060tlrl c1060tlrr
noncomputable def c1060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727112132) c1060tll c1060tlr
noncomputable def c1060trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26e9adab6d53d66b6adb54059adab6d59d6686adb54003adab6d53ba6b6adb54ee9a1ab6d59ba686adb54003a1ab6d53d660021b5675980086d5016686adb54f59a1ab6d5
noncomputable def c1060trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3a810d5ceacea043573807a810d5ce74dc043573ab37010d5ce2cea0435738002810d5ce01dc0435738000010d89e00000434e08000356d3820000d5b6278b37010d5ce
noncomputable def c1060trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704132454101) c1060trll c1060trlr
noncomputable def c1060trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26e980087373d660021cdc0598008737acead5b573800380087373ba60021cdc07ab56d5ce2cead5b5739d37356d5ce01dcd5b5738b37356d5ceacdcd5b5739d3ab56d5ce
noncomputable def c1060trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d66b6adcde759adab7370166b6adcdcee9adab7379ba6b6adcdcf59a1ab7379d6686adcdcee9a1ab737000e86adcdc059a1ab7379ba686adcdc003adab737
noncomputable def c1060trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704084600631) c1060trrl c1060trrr
noncomputable def c1060tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727111118) c1060trl c1060trr
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2674019829461) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab6810d5b5686ac0040000), (unpackWindows 16 3 5 0xaceae9d4b3a80f59d667ace6e99dd3016759b9d37166e01dc001c0028000), c1060t⟩
theorem c1060tlll_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tlll.values = true := by
  decide +kernel
theorem c1060tllr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tllr.values = true := by
  decide +kernel
theorem c1060tll_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2969702554028) c1060tlll c1060tllr (by decide +kernel) c1060tlll_closed c1060tllr_closed
theorem c1060tlrl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tlrl.values = true := by
  decide +kernel
theorem c1060tlrr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tlrr.values = true := by
  decide +kernel
theorem c1060tlr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24060279481) c1060tlrl c1060tlrr (by decide +kernel) c1060tlrl_closed c1060tlrr_closed
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727112132) c1060tll c1060tlr (by decide +kernel) c1060tll_closed c1060tlr_closed
theorem c1060trll_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060trll.values = true := by
  decide +kernel
theorem c1060trlr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060trlr.values = true := by
  decide +kernel
theorem c1060trl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704132454101) c1060trll c1060trlr (by decide +kernel) c1060trll_closed c1060trlr_closed
theorem c1060trrl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060trrl.values = true := by
  decide +kernel
theorem c1060trrr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060trrr.values = true := by
  decide +kernel
theorem c1060trr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704084600631) c1060trrl c1060trrr (by decide +kernel) c1060trrl_closed c1060trrr_closed
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727111118) c1060trl c1060trr (by decide +kernel) c1060trl_closed c1060trr_closed
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2674019829461) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 1535188407
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30f40f203f803130c4c000003000f00003d
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1727188407
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0cf00f00fc030c0f00030000030003003300
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0f203f83c300f4c3d00c4c313cc4f3d
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 1791188407
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc0ff03cc0c300cc0cf033003c00c000003000f003f00
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c80fe0f0cc3d0cf4f3130c433100f4f3d
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 1855188407
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c73c0c303cc0ff033003c00c000003000f003f00
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c3c3030ccc33f0c0f20cf8f3d00f4c3d0cc80fe
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 1919188407
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff00031c303cc0cf033003c00c000003000f003f00
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0030c0c3c33cf40f23cc403d30f40fe
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 2111188407
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0ff83f303c8cfd3ff40fe00f403130c4c000003000f000c3d
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 2367188407
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c03f03cc0c300cc00f033003c00c000003000f003f00
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0fe3cf40f20fcc03d30f433100c4c313cc433d
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 2559188407
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccc0f30f40f203f803130c4c000003000f00003d
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 2562388407
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc3c8cf2f3c803dc0f40310000c00c0c40f2
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 3928788407
noncomputable def c1070tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f300f0c00f300f00000000c0000c00030c0
noncomputable def c1070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f4003d0c0f433310c0c7303100cc73331
noncomputable def c1070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1070tll c1070tlr
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3f300303338ccce0c03c00ce033c8ccf2003c8333dcccf4c032303c8c0ce
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1070t⟩
theorem c1070tll_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tll.values = true := by
  decide +kernel
theorem c1070tlr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tlr.values = true := by
  decide +kernel
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1070tll c1070tlr (by decide +kernel) c1070tll_closed c1070tlr_closed
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 3935188407
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330030c03c3000cc03c00000c000000c0000c000c0c0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d0ccc73331000f730313f30000310c0c40331
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303380cf2333c800ce300c800f200cf4333dcccf4c0f2
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c33033333b300300c0f3303
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 3957588407
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1e4d00002da1000000000a7950000053efca9dffe4d029f7e60ffe4d00151e603fe4d029f7e60000000000228101e4d00151e606e1bb0000050800007029f7e48000050000050800000000001003c9a8000001006e1a8000001003c9bb000005083fe4d00151e60
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xfc9b80014fbb6fc9b8000006aa000f20014fbb6000007df953829370d0000a7ed000000014f382000f2000006aaffff253efcab501ff253efcab53fff253efcab53fff202a3cab5000f202a3cab501ff202a3cab5ffff202a3cab501e4d0000a7ed
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2593803764510113) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x3fff2029f76f2ffff2001516f2000f2029f76f201ff2001516f23ffff7df95fcafffff7df95fca3fff2001516f2000ff7df95fca3ffff54795fcafffff54795fca000ff54795fcafc9b80000a8be0000754795fca01fff54795fca01fff7df95fca
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xffe4d0014fc5ffffff53efc95701e4d0014fc5f01fff53efc957fffff02a3c9570000753efc9573ffff53efc95701fff02a3c957ffe4d0000ac47000ff02a3c957000070000a93f01e4d000004039370d000004033fe4d0000ac473ffff02a3c957
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4503539541833458) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1066217041340606) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x53efc02a3c029f7001510014f0000a00000), (unpackWindows 15 4 5 0xfffff3ffff01fff000fffc9b8ffff23fff201ff2000f29370dffe4d3fe4d01e4d0000700000), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2593803764510113) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4503539541833458) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 3) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1066217041340606) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 3963988407
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c4c31f0c7c0000030003000031
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c80f230f7c3dc0cb0f2
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80fe3fcbff2c0fb0fe
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c03303cccf
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 3970388407
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0c803dc0f40310000c00c0c40f2
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 4226388427
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc0c403dc030000300000c00c7032
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 4226388447
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc0c403dc030000300000c00c7032
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 4226388527
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030003d
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 4226388587
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f003c800030c00c0031000f4000c00000300030030c032
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 4226388627
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc0c403dc0f0000300003c00c7032
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 4226388727
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x935c0003288000015138200015d5ce08fd922babb500008aeae7407922babb5ef648aeaed40000002281000e04575224d70008ae43c9a04574e00000000100000a00014200790008ab4ec9a04574e0000000a895
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xef7a8aea57c07ea2ba95f3f7a8aea57fb268008757000e002a51cf268008757000e8aea57cf2680004033f640455babbd901156eaef7b5d5fb28003d757eca01fb5d5fb28fded757eca01e40455ba9aec8000403
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32480691882) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x22ba022a00280040000), (unpackWindows 11 3 5 0x1def4fde80fdef647ec807949aeec9a79340038000), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32480691882) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 4226388767
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc0c403dc0f0000300003c00c7032
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 4226388787
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d030f4003100cf0c33c030c43300300f03c0000000300000c00cc3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03c3cc3cc30c0cc3cf30f3c03ccc0c00f2330c8c332cc00c30c3
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 4290388407
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0c803dc0f40310000c00c0c40f2
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 4357588407
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c00e33cbcf2c0380f2c0f7032c0c4000300003100f70f2
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 4373588407
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c003d000003000000c4c032
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 4389588407
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c03e33cbcf2c0f80f2c0f7032c0c4000300003100f70f2
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 4405588407
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e00022ada0db0000ca201e00001aa8000014f3823f608aea6d7bd822ba9b500015d4ce0800022ba99d00000008a04000000a7953c1a04575600000000100000a00014200038115d40ec1a045756007822ba9b5
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xec1a0022d5fbdea2ba84f3c1a0022d5c07ea2ba84f000e002a0fc003a2ba84f3f7a8aea13cf0680004033f600455babbd801156ea836c0022b9807ed753ec23f7b5d4fb0bbded753ec201e00455ba9b6c8000403
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1031093954) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x22ba022a00280040000), (unpackWindows 11 3 5 0x1def4fde80fd836ddec0fd800f0ec1a78340038000), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1031093954) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 4568788407
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d0c0f7303dcccc403310ccc4003d3f300f0c00f300f0000000030000c3000031
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fcc0cc0cce33338300f003380cf2333c800f2cccf4c032303c8c0ce
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 4575188407
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320ccf7333dcc0f4003d0c0f4033d3f300f0c00f300f0000000030000c3000031
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccc03330cccc300f33338c0ce03338ccf2303c80cf20033b3033
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 4597588407
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x9370d00002da50000016efca9d01e4d00002da500000000022813fe4d00b77e60ffe4d00b77e60000000000a7953fe4d00051e600000700b77e4801e4d00051e606e1a90000010000000000001003c9a9000001000000500000508ffe4d00051e60
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x714795fca000ff14795fca000f20005bbb6fc9b80000068a000f2000006aafc9b80005bbb6000000014f3823fff216efcab5ffff216efcab5ffff200a3cab501ff200a3cab53fff200a3cab501ff216efcab500000ddf95382
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039392819893) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3fff200b776f2ffff200b776f2ffff2000516f201ff2000516f23fff2000516f2000f200b776f23c9b8000028ee3ffffddf95fcafffffddf95fca000ffddf95fca3ffff14795fcafffff14795fca01fffddf95fcafc9b8000028ee
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1e4d0005bc5fffe4d0005bc5f3ffff16efc9570000716efc95701fff16efc957fffff16efc9573ffff00a3c957000ff00a3c95701fff00a3c9573fe4d00002c479370d00000483000070000a93fffe4d00002c47fffff00a3c957
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33316061316227) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35180420620234) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x16efc00a3c0005b00b77000510000a0000200000), (unpackWindows 15 4 5 0xfffff3ffff01fff000fffc9b8ffff23fff201ff2000f29370dffe4d3fe4d01e4d0000700000), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039392819893) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33316061316227) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35180420620234) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 4603988407
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f40310000c00f003031
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2c0c80f2c3cbcf2
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1091tll c1091tlr
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33fb03e03fb0fef3fbffe
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 4632788407
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3310ccc400313f303fcc03c0c4f0c0fc303f0000000030000c3003cc0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33d300cb333df0cf4333d3ccf7f03d00cf4003d3ccc7f3313c0f4c33d
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cefc33830ce3f3cbfcf2cc33bccf20f3c80cf2303cbc0f2333cb3cf2
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f0c03f300fccc3cfcceff3383cce3333bcccecf33b3033
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4639188407
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8003dc00f4f03d000c70031000003000fc000f031
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3f300f00c3f030fcc33b3033c03c8c0f20c338300f
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 4667988407
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7c3100f40310000c00f003031
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f2f0f703203c8cf2
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0feffcb03e03f8cfe
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 4866388427
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4031c0c40cc0000c0000330cc
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 4866388527
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3d300c8003130f30cfcc000f43f00303303c000000030000cc00cccc
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f33f3cc3cf3cf3cffcf3c33ccccc00f230cc8cf32cc0cf3f33
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 4866388587
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4033d33330003100cc43cc03033030c0000003000033000ccc
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fccccc300fcc03f303300ccc0cf2003c8c0f2333c83333
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 4933588407
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80fdc3f7032c0c403d0000c0000c703d
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb00e
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 4936788407
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80fdc3f7032c0c403d0000c0000c703d
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb00e
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 4949588407
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3100c0033003cc003c000000030003c000fc00
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc32333f4c3fd300c83c3d000f4303d030f4c0fd
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccef0c3800cef033bc00e003c833f20ffcbcc0e
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cf0f03cf0cf3f33f3cf3cf0cf3333cc3cc300f
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 4965588407
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80fdc3f7032c0c403d0000c0000c703d
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 4968788407
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f203f4c3df0f70fd00f703130c7c000000c0000c703d
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30cccfef3f8c0f03fbff2c0fb3f2f3c83f23fcb0fe
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 4981588407
noncomputable def c1103tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffe4d06f91e606e1bf0001be4801e4d06f91e603fe4d06f91e6000005df2b7508000000000010000000df2b71000000500000508000ff0001be48
noncomputable def c1103tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf2df23cab56e1b800009a9d000f200009ab5000000000a795ffe4ddf2b7e60000000000228100000e56e228100000e56ea795
noncomputable def c1103tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1124035340238432) c1103tlll c1103tllr
noncomputable def c1103tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6e1b800000382000070037cafd9370d0037cafd3fff2e56fcab53fff2df23cab5ffff2df23cab501ff2e56fcab5ffff2e56fcab5
noncomputable def c1103tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x700135fca000f2df2b76aafc9b806f95bb6c37f200000da600000add4f3820000006f95b9e01ff200000da6000f2000006aa
noncomputable def c1103tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1373058) c1103tlrl c1103tlrr
noncomputable def c1103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35127986211509) c1103tll c1103tlr
noncomputable def c1103trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfffffadf95fca01fffadf95fca3ffffadf95fcafffffe4795fca000ffe4795fca01fffe4795fca3ffffe4795fca000ffadf95fca
noncomputable def c1103trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfc9b80001b6f23fff2df2b76f2ffff2df2b76f23fff206f916f2fc9b80037c8d69370d00135fe201ff206f916f2ffff206f916f2
noncomputable def c1103trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1066217044953302) c1103trll c1103trlr
noncomputable def c1103trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xffdf23c957000ff000099576e1bf000099573fe4d0037cc4701e4d00000483000070000a93f00007e56ea93fffe4d0037cc47
noncomputable def c1103trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9370d00000c6f01e4d06f95c5fffe4d06f95c5f3ffffe56fc9573ffffdf23c957fffffdf23c95701fffe56fc957fffffe56fc957
noncomputable def c1103trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35183820786007) c1103trrl c1103trrr
noncomputable def c1103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3438202924827779) c1103trl c1103trr
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33897930698) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x37ce56fcdf23c0001bdf2b706f9506f91e56ea0000a0000900000), (unpackWindows 17 4 5 0xfffff3ffff01fff6e1bf000ff6e1b8fc9b8ffff23fff201ff2000f29370dffe4d3fe4d01e4d0000700000), c1103t⟩
theorem c1103tlll_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tlll.values = true := by
  decide +kernel
theorem c1103tllr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tllr.values = true := by
  decide +kernel
theorem c1103tll_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1124035340238432) c1103tlll c1103tllr (by decide +kernel) c1103tlll_closed c1103tllr_closed
theorem c1103tlrl_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tlrl.values = true := by
  decide +kernel
theorem c1103tlrr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tlrr.values = true := by
  decide +kernel
theorem c1103tlr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1373058) c1103tlrl c1103tlrr (by decide +kernel) c1103tlrl_closed c1103tlrr_closed
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35127986211509) c1103tll c1103tlr (by decide +kernel) c1103tll_closed c1103tlr_closed
theorem c1103trll_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103trll.values = true := by
  decide +kernel
theorem c1103trlr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103trlr.values = true := by
  decide +kernel
theorem c1103trl_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1066217044953302) c1103trll c1103trlr (by decide +kernel) c1103trll_closed c1103trlr_closed
theorem c1103trrl_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103trrl.values = true := by
  decide +kernel
theorem c1103trrr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103trrr.values = true := by
  decide +kernel
theorem c1103trr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35183820786007) c1103trrl c1103trrr (by decide +kernel) c1103trrl_closed c1103trrr_closed
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3438202924827779) c1103trl c1103trr (by decide +kernel) c1103trl_closed c1103trr_closed
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 3) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33897930698) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 5013588407
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf32003c8cc32030f4c03230cc83f00000c43c000000030000cc00003d
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f33f3cc3cf3cf3cffcf3c33ccccccfce33338c3cecc0cf3f33
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 5045588407
noncomputable def c1105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e09aea6d4fd826ba9b500000008a04000000a79500009aea677b068135d583c1a00675600038135d400000000040000280005083c1a04d7563b068019d58
noncomputable def c1105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x780009ab6000f5d4fb0a0db0009a9e836c000329807800006aa836c0000e08000014f38201e00cea6d4fd8033a9b5ef600cea6d40005753382
noncomputable def c1105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112471796149) c1105tll c1105tlr
noncomputable def c1105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xef600065ba9b6380004833f6004d5babbd801356ea3f600065ba8fdee753ec2ef7b9d4fb08003e753ec23f7b5d4fb0bbded753ec201fb9d4fb0807801356ea
noncomputable def c1105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b068009b57ec1a0002d9cfde833a84fef7a0cea13cf068009b573f7a9aea13fbdea6ba84f000e002a0fc003a6ba84f01fa9aea13c07e833a84f
noncomputable def c1105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032536982659) c1105trl c1105trr
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34048655042) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xce935d0019026a00280048000), (unpackWindows 11 3 5 0x1def4fde80fd836ddec0fd800f0ec1a78340038000), c1105t⟩
theorem c1105tll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tll.values = true := by
  decide +kernel
theorem c1105tlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlr.values = true := by
  decide +kernel
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112471796149) c1105tll c1105tlr (by decide +kernel) c1105tll_closed c1105tlr_closed
theorem c1105trl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trl.values = true := by
  decide +kernel
theorem c1105trr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trr.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032536982659) c1105trl c1105trr (by decide +kernel) c1105trl_closed c1105trr_closed
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34048655042) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 5061588407
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03dc0cb0310000c0000c403d
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf20038c0f
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 5077588407
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3000f000fc0000c00f00000000c0000c000cc00
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f4003d0c0f40c313cc0000310c0c43c31
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cec303b030e0033800f2300c8cc3230ccb000e
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3cc0cf3333c300fcf0cf3333cc3cc3c0f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 5093588407
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03dc0cb0310000c0000c403d
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf200f8c0f
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
