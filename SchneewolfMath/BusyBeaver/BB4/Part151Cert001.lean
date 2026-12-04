import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c55M : Machine 4 := unpackMachine4 17088396677
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d3601ce6e0002badcca08d36000e6e0002bb2eca0000000006016628000180000a0001630002f32eca0
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e65c54ab3000371500019765c5400065c82818d3739ce6e0ab300002810000000ca040005b88281
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2426000587192) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1560000c0811a0e7376d046939cddb411a4e6edd90001375b91411a006edd9046839bb76411a007376d
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2339bad4c055806eb1b002239bad4c0003adc4030023375a8c80003b2e4030001ccb900c0003acc897
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296212018) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685598253) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xeb72dcce5d99bac375a7398e7300e7ccb9d974e6e1cdc01b80018000), (unpackWindows 6 3 5 0x11a0011015655980028000), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2426000587192) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296212018) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685598253) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 22208396677
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa930003615000a36514940000003281000aca2b2f0a9300002810001453ca0732b80718b0ccae38c62c0002800048c000000006012628000180ccae000e2c332bc6318b0
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c8e2ca4b017318b292c000328a797017236524a805cc59492a015201b286cb99463165d000b1651594b99007165d2e6438b2f44b99462cbd12e6438c59740548000302
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796985314257) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x116506ca46311c6201c63160e2c00d8ca280018000), (unpackWindows 6 3 5 0x5c9732015254980028000), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796985314257) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 23488396677
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32d22812acc000dc54ab300002810000000ca0400055c8281000aeabaa80002daaeaa0000000006016628000180000a0001630002c996ac8
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1265a46c0005aae4030000e93225c055806e91b01560000c0800049913020000cb55c540028dd262d000ce932d140003aae403
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90003221) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24cb32d5abaa374ad573aae00dce9300018000), (unpackWindows 4 3 5 0x15655980028000), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90003221) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 515596677
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf333c3cf0c3c3fc303cf0f0cf03cc30f00cc0030c0c0c30ccc33f0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff1f3c73f1c3c733103c4cf1c0c7ffc00c73fc33f3cfc3ff0331
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0bcc23f0bf02f008f02330b002cf34002c33700dcc340cd0f34c02
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f00ffce300c303f33bf0e333bc0ec038c0e3c38fce
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 518796677
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffc33c0ff000c0c303cc0c3c
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cdc3c73f10cc733103c700d
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bfc2003b00ef00bf02000b002300bcc2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc03fc3bcceff3bc03
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 521996677
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c4ffc00c43313cf0ff030f0f3000c0c3033c0cfc
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0200083cdcf37002033430dcc3400d0fc73f1c0370cd
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30e303800ec03bc0ecf0bcc20f080c2cc0bf02c30bfc2
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f303000f3ceff3bcce033b0ce0f3b003
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 525196677
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cccfc03ff0cffc330f0000c330300c3c033f0
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c0cdf0334cf3100cc4c33103cc400f1
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30380c020f00bcfcdf0f340fcd33f34f002
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0ccf030fc0cf30300c0cc3030cc0c0f03
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xf0fc300), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 531596677
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d2e01c62e134b80038b86d2e000e2e134b80718b8000a0001230002ba4a48c0000000060126280001800000e9286000003a4a694
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a6838baf24a9300037152a6801baf240da006ebc92a4c0000a0400000032816d2e38c62e134bc6318b86d2f18c62e00004943281
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325951817912) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3749498a9a463175d036918c5d740548000302036801c5d74a9a0e3175d2a6918baf240da462ebc92a6801c5d740da0e3175d
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b18ba54c0548e2e953001a38ba54c054c62e953001b174a8a800045d25360152374a8a80068dd2a2a0153174a8a8054806e91b
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744301862) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58533800905) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x117486e946311c6201c63170e2e00dce9280018000), (unpackWindows 7 3 5 0x6d0a9a000d015254980028000), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325951817912) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744301862) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58533800905) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 534796677
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe931c54003498eaa12acc0000a0400000032812acc000dc5406ac9918b801aac8c62e0002800058c00000000601662800018001aae9322e006ac6318b8
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc8ba46c000462e91b000a37498b8000498e403015601ba46c05580003020000c720c080033231755000d18bab240034991755000d18c5d5400045d2302
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 857926345) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x374a318b231932318b9917498e00dce9300018000), (unpackWindows 5 3 5 0xab2acc00180028000), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 857926345) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 537996677
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffc33c0ff000c0c303cc0c3c
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cdc3c73f10cc733103c700d
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bfc2003b00ef00bf02000b002300bcc2
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03ff38c033c3bf0ef33bc03
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 553996677
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3c33f0ffc33c0ff000c0c303cc0c3c
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cdc3c73f10cc733103c700d
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbcc2ff0803ef008f02000b002300bf02
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03fff8c03f0fbf3ef3fbc03
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 557196677
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf303f0334f0020f0fbc031000c330300c0f000f1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 563596677
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3333ccfcf03c3c0c0f3303ccf0f333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fc7c0f1f33c7cf31f30c7c331003c73ffcccff03ffccf3f030fccc3f03cfc0cff3c031
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff08fcc23cf08ff023f008f3023c30bcfcdf3337c3cdf3c37c00df3037c30df0334f002
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff033f00cf3033fff8fcfe3cff8f0033fcf8fc3e3ccf83c3ecc0f8f03ecf0f8f0fe
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 566796677
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe935c5400349aeaa12acc0000a0400000032812acc000dc5406ac9b18b801aad8c62e0002800058c00000000601662800018001aae9362e006ac6318b8
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd8ba46c000462e91b000a3749ab800049ae403015601ba46c05580003020000d720c080033631755000d18bab2400349b1755000d18c5d5400045d2302
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 862120649) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x374a318b631936318b9b1749ae00dce9340018000), (unpackWindows 5 3 5 0xab2acc00180028000), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 862120649) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 569996677
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c4ffc00c43313cf0ff030f0f3000c0c3033c0cfc
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00bf02c00b3cd0008c02c33730d033700dcfc400d0c343cd
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb0fef0fb03e30fbf3eff0b3c23f0bcc2c308cc20f0803e
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fffe000f3fef3f83fe3ffb003
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1856396677
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f3c3300c0f33030000c0c030f00c0c330
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4f0f1fc3c400f13ccf3f33cf00c430f1
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c70tll c70tlr
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff03c3c0f3f03cf00ffcc0c300ffc03ff003fc308f0033c00bfcf1f0037c0cdfc008f303
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 3136396677
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56007375d002039cdd74ab300037152acc0000a040000003281015801baf4410b80739b8042e39ce6e0002800058c0000000060166280001802b2e000e6e010bce739b8
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa39bb0cc0004e6ec430001376205c055806ea1b000a37518bc00061084030000ec2100c0558000302002039baf840084e6ebe10000842100c0004dd8403
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2229745501) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9bb139cc73980739cdc39b80373b08c21084200018000), (unpackWindows 6 3 5 0x800ac015655980028000), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2229745501) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 4416396677
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03c0c0fc303c330300c08c3023cc0fc0cdc03c4c0cdf00c40030cc0c0303c003c4f002
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 8256396677
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6daa01c62e136a80038b86daa000e2e136a80718b8000a0001230002ba4a48c0000000060126280001800000e9286000003a4a694
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a6c38bab24a9300037152a6c01bab240db006eac92a4c0000a0400000032816daa38c62e136ac6318b86dab18c62e00004943281
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334273317048) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152374aca8a9b4631755036d18c5d540548000302036c01c5d54a9b0e317552a6d18bab240db462eac92a6c01c5d540db0e31755
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b18ba56c0548e2e95b001a38ba56c054c62e95b000a374949c002c5d25270153174aca8006c5d2b2a015201ba46c00045d2537
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759324970) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58802236105) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x117486e946311c6201c63170e2e00dce9280018000), (unpackWindows 7 3 5 0x6d8a9b000d015254980028000), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334273317048) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759324970) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58802236105) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 17216396677
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fcf0fcf302f0334f0023cc0fc031003c4303c000c33030cc0f3c0f1
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 22336396677
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15601ba06c0028dd06af0000d72100c00021084030000e42100c00041ae4030000e835c5400000032812acc000dc54002800058c0000000060166280001802acc0000a040558000302
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdd0835c01b9d06b5c8721084200018000), (unpackWindows 4 3 5 0x15655980028000), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 4544396677
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf340cdc3c400dc337031ffc0c3cf3c003030c0cf03fc00f1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ffccf3333ccc30fc0cf3c200cf0c2f0080c20f08333
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 17344396677
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c0c30f0c3cf0
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340cd03c70f1c0370cd
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfc2ff08cc23f37fcdf00bcc2
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 22464396677
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c433f00ffc0303cfc3c03cf0000c330300c3c3fcf0
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc03333cccc0f333cf340fcdf03340ccd00f34f002
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3f00), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 768396677
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc0203370cd0ccccf103c70f1f0f003030c0c3cc0c7cf1
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 832396677
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c700d033703100c0c3030f00f1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc33330bcc230cc333
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2176396677
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c303030c3031
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333c337c020cccf33
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 3456396677
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 4736396677
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c3030f3031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33f008333cccff33
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 8576396677
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c7c3c00c0c3030f3031
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33f008333cccff33
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 16256396677
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c3cc0c7c3000c0c3030f3c31
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc333f337c02cccccf3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 17536396677
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccf0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 22656396677
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30d003c40cf1f0034333c000c330300c0f3c031
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c008fccdff3340ccd0c334f0cdfc3343ccd
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300cccf333fccccfc333f308f033fc0cffc33
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfff03f0f3cffcf33c0fc033f
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1027596677
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c400f10f3f0fcfcff3f0303cfc0f33030000c3c030f03c3f0fc
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccff00e3cc3bf30ef0334f002fc3c4f3f1fcfc7f002
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1030796677
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30e3cccfc0cd003c7c0f13c0083cfccf3f0303c000c33030cc0f3c031
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 1043596677
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccccf3023cc3bc0cd003c7c0f13c00b3cfccf0f03cfccc0f00030cc0c0303c0f0f3c031
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1049996677
noncomputable def c91tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c91tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3c0f0f33c3ccccf0303ccf3c333f0cffc3303c
noncomputable def c91tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c91tlll c91tllr
noncomputable def c91tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc7c031030c7cc31ccff33ffccc3f03cfccf3f00031
noncomputable def c91tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30df3fc7c00df303403f1003c7c0f1f33c7c3f1
noncomputable def c91tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c91tlrl c91tlrr
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c91tll c91tlr
noncomputable def c91trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0800023c008fc02f3337c3cd00337c0cd03337cfcd
noncomputable def c91trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ef0038300ecc038ffc23c308fcc23cf08000e
noncomputable def c91trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c91trll c91trlr
noncomputable def c91trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0eccc38f30e0fc38fc0ef30383c0ecf038330e
noncomputable def c91trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333f0cc03333ccccffce3c338fcce3cf38f033
noncomputable def c91trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c91trrl c91trrr
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249613) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c91t⟩
theorem c91tlll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlll.values = true := by
  decide +kernel
theorem c91tllr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tllr.values = true := by
  decide +kernel
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c91tlll c91tllr (by decide +kernel) c91tlll_closed c91tllr_closed
theorem c91tlrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrl.values = true := by
  decide +kernel
theorem c91tlrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrr.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c91tlrl c91tlrr (by decide +kernel) c91tlrl_closed c91tlrr_closed
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trll.values = true := by
  decide +kernel
theorem c91trlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trlr.values = true := by
  decide +kernel
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c91trll c91trlr (by decide +kernel) c91trll_closed c91trlr_closed
theorem c91trrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrl.values = true := by
  decide +kernel
theorem c91trrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrr.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c91trrl c91trrr (by decide +kernel) c91trrl_closed c91trrr_closed
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249613) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1062796677
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c4fcfcff3f3f03c000c330300c0f03cfc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccff33e3cccff002fc3c7c0cd3c008f33e
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1065996677
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7c00d3f3f3fcfcf00c4f0fcfc3f0303c000c330300c3f03cfc
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccff33e3c0cff0333c0fbf03e3c00bf002fc308f33e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1075596677
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccfc0cd3c008f33e0f3f3c031000c330300c0f000f1
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1081996677
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0337c031003c403f10c0f030fc000c33030033c03cfc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3cfe00ff8f3333ccf8ff3e3c0080fc23c0f830fe
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 3648396677
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x279a0000281042601bb372109806ecdc2a4c0000a04002800048c000000006012628000180cd0a0000602109800acdc
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x420375e6c610801579b10020375e6c40028dd76259e680001434a9300037159e68000dc5410801579b1
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xebb205e13c8000a2a84f2000e8ea1098dd76650426055d99610981576650426375d9940548000302
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84f201baf4e1083aec84f84f2002af4c0083aec84f0020abb213c1082aec84f8420abb213c1083aec84f
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683249563) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269904730545) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6eb815700dc00280018000), (unpackWindows 11 3 5 0x109e679a4213042708401080010015254980028000), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683249563) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269904730545) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 4928396677
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3315db9bca2365549777900038b18a4c000d85400000032812a4c000d8540028d955252a4c0000a0400d8d98bd4bcb63662f50002800048c000000006012628000180bca200012322930000281
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c3662b2ef270d98acb945201b2a6c00032aa717015201b2a6f77932aa74706ee01b25880070d9592abc9c36564a8054800030203a401b31564e9006cc5594520000c0a5bb806c962
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3812105477561) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd981b2a01b00018000), (unpackWindows 14 3 5 0x2f2d801b96ee0ddf7795e51bc9c003a51480a98a4c54980028000), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3812105477561) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 8768396677
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13c9806ede401537642fc13c9e5904dc000b96412313c9dd904dc4f26002b7900006590180000a0001233742800018000000000601262800018000017640600002dd9048c
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28dd96252a78c85e6c4002b2176252a4c000dc567ba00037154f26c85d89400000032810000c80ca04a93000028101539642fc3934e590bf09ee80000a067ba000050d
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3931201145840) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54ab2ce42e4d2acb3908054c2ece42e4f600028ab93d8003a3ae4d30bb39093c9815966d4f2637659b4a9e0dd99b12a7805666c669e01599b19a7837666c40548000302
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe4f6002b34f93d806ecd39a78acb213ca9e3b2c84f9a78ecb213ca9e42ec84f9a790bb213c0003b2c817e4d2ecb390800042ec817015201bb26ca9e2b2c84f
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22744845890) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653805443505) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1bb2056590be590bb2001b9d962b2c85d800280018000), (unpackWindows 10 3 5 0x269e153ce4f73dd13c9f269015254980028000), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3931201145840) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22744845890) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653805443505) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 10048396677
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5dd22812acc000e054ab300002810000000ca040006e09281000aedc3290002b2eedc8000000006016628000180000a0001630002c2eedc8
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558070b9b01737732f4c0003b704830000cbba45c00042ee9172e690bb99b40558000302000a385dcb4002b9977652e68cbb99b405cdddba42
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98416661) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eed8e17732eedc003842ee65dd77300018000), (unpackWindows 5 3 5 0xb9015655980028000), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98416661) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 11328396677
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcebb3704b9a5d5754d000a375d8940004dd72812a4c000dc540032aecdc12a4c0000a0406d8dd79b0000b79bb370002800048c00000000601262800018001b7755e6c00000003281
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5caaeabd30172ebaaf4c054806eb9b0000abb205c0003aec817000179bae6c0005d903020172abce8e80033af376d000b755d9940032af376d01520000c0805cbaf3a3a
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797267817805) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1baf755dd79aaf3bcdc01b9d762aec75d4aba80018000), (unpackWindows 6 3 5 0x5c80a92a4c00180028000), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797267817805) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 12608396677
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003a49281df2b974b790ab30000281aeec0000a04002e5d2da4df2a00337937628000180000000006016628000180000a00016337ca8070de4
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37ca819976ddf2a3865db6bbe0e19ab92ef8e966ae6bbe3a59ab92ef80666ae6bbe0199ab92acc000e056bbb0003815000a3865cb4bbe0e19ab9
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005134931469) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1974920c000432e917e5770cbb92805dcb2ee4ae5772cbb92805db32ee4ae576ccbb92b95d8000b32df2ae965db40558000302e576000ed0805dc32ee4a
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5de5d2cf3e577974b3cebbe4b2e957e576003336f95d8070cdb2ef90cba55ebbe432e957015601c326cbbe332e957aef8ccba55cbbe4b2e957
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78833943) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732272493) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xe96470c8199cba401c2597432e665c00300018000), (unpackWindows 10 3 5 0x2bbe177ce57602eebbb6f95015655980028000), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005134931469) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78833943) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732272493) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 15168396677
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3865cb40003335e4d0000000ca0400057892812acc000e054009e599ab800263866ae0002800058c000000006016628000180000b9af3690ab30000281
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x176ccb336c05dc32ccdb0000ccba65c000432e997015601c326c05db335b7201770cd6dc8002e59976d2eed9665954bbb0e1965501560000c0800066bc483
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70475341) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x335e0e19cb330cd599a80708658ccb00018000), (unpackWindows 5 3 5 0xbb015655980028000), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70475341) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 16448396677
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x279a0000281046601bb372319806ecdc2a4c0000a04002800048c000000006012628000180cd0a0000602319800acdc
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x462375e6c631881579b10022375e6c40028dd76259e680001434a9300037159e68000dc5411881579b1
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xebb225e33c8000a2a8cf2000e8ea3198dd76650466055d99631981576650466375d9940548000302
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8cf201baf4e318baec8cf8cf2002af4c008baec8cf0022abb233c118aaec8cf8c62abb233c118baec8cf
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683249563) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411772869041) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6eb815700dc00280018000), (unpackWindows 11 3 5 0x119e679a4633046718c41188011015254980028000), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683249563) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411772869041) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
