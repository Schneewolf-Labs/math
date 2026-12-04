import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4123M : Machine 4 := unpackMachine4 2617356477
noncomputable def c4123tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25558007c5c2ad60003172ab58000c5c0156001f17012a80edc4400000000600002800040c000a03b711252a80edc44
noncomputable def c4123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x255580175e104a476c6ae65291db1ab90156005d78652a9db172d000076c4a040029db172d04aa76c5cb40091db1ab9
noncomputable def c4123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4123tll c4123tlr
noncomputable def c4123trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5580ed8ae2af00002e7aabc0000b9e000a001da896bc000038204aa03dd78652a80f75e101500000e0800000ed896
noncomputable def c4123trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a4d8ba55c009362e95704a4d8ba55eab580076e20170001eeda55c0007bb62ad6001db88000362e917
noncomputable def c4123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2565572843694) c4123trl c4123trr
noncomputable def c4123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672101857) c4123tl c4123tr
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6203b40038000), (unpackWindows 11 3 5 0x1295412aca5204a4004a555d56b2ad602ac0028000), c4123t⟩
theorem c4123tll_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123tll.values = true := by
  decide +kernel
theorem c4123tlr_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123tlr.values = true := by
  decide +kernel
theorem c4123tl_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4123tll c4123tlr (by decide +kernel) c4123tll_closed c4123tlr_closed
theorem c4123trl_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123trl.values = true := by
  decide +kernel
theorem c4123trr_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123trr.values = true := by
  decide +kernel
theorem c4123tr_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2565572843694) c4123trl c4123trr (by decide +kernel) c4123trl_closed c4123trr_closed
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 2) c4123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672101857) c4123tl c4123tr (by decide +kernel) c4123tl_closed c4123tr_closed
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 3897356477
noncomputable def c4124tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1500000e096bc0000382000a76c5cb405580175e1000a03dd7840558007c5c0000000ca0400280edc4400000000600002800040c2ad600031700001db1281
noncomputable def c4124tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ad6001db88000362e9170170001eed80091db1aba0000d8d7728abc0000b9e000a001da8800046bb3820001b39ce080005767382000003b625805580ed8ae
noncomputable def c4124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30307202) c4124tl c4124tr
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46bb6c6a76c4076d767d9ce739c0038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4124t⟩
theorem c4124tl_closed : every (GhostNGram.checkLocal c4124M c4124S 2) c4124tl.values = true := by
  decide +kernel
theorem c4124tr_closed : every (GhostNGram.checkLocal c4124M c4124S 2) c4124tr.values = true := by
  decide +kernel
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 2) c4124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30307202) c4124tl c4124tr (by decide +kernel) c4124tl_closed c4124tr_closed
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 7737356477
noncomputable def c4125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab5b62ec5c000aedb7110ab58000c5c0156001f170002c5d240c0000000060000045d2180000a000103000280edc44
noncomputable def c4125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c5d75e1000b56c5cb405580175e1000a03dd7840006db12810000000ca040003a43281000076c4a040029db172d
noncomputable def c4125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23024483420) c4125tll c4125tlr
noncomputable def c4125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c6ad8ae000a001da88002c5db6a2015603b62b80003b6d89601500000e096bc0000382000003b6258abc0000b9e
noncomputable def c4125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8ba45cab5b6356e22af0d8bafb8054362edca0171176eed96bc1db1aba5af156c6ae8ab580076e2
noncomputable def c4125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24696093622) c4125trl c4125trr
noncomputable def c4125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733443553) c4125tl c4125tr
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1176db1ac5d2ab6276c5b173b6d8d5a03b40038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4125t⟩
theorem c4125tll_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125tll.values = true := by
  decide +kernel
theorem c4125tlr_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125tlr.values = true := by
  decide +kernel
theorem c4125tl_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23024483420) c4125tll c4125tlr (by decide +kernel) c4125tll_closed c4125tlr_closed
theorem c4125trl_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125trl.values = true := by
  decide +kernel
theorem c4125trr_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125trr.values = true := by
  decide +kernel
theorem c4125tr_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24696093622) c4125trl c4125trr (by decide +kernel) c4125trl_closed c4125trr_closed
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 2) c4125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733443553) c4125tl c4125tr (by decide +kernel) c4125tl_closed c4125tr_closed
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 10297356477
noncomputable def c4126tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280f55d901500000e080001db1281000a76c5cb405580155d92ad60002d500558007b5400000000600002800040c000a03b6d100000003281
noncomputable def c4126tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab580076da0000d8ba45c00280076a2015603b62b805b0007ab600011748e0800000ed8960000739ce0800048e73820000e91ce08abb0000a9e
noncomputable def c4126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1562025919362) c4126tl c4126tr
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45d23b62d8b8076ba4791ce739c0038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4126t⟩
theorem c4126tl_closed : every (GhostNGram.checkLocal c4126M c4126S 2) c4126tl.values = true := by
  decide +kernel
theorem c4126tr_closed : every (GhostNGram.checkLocal c4126M c4126S 2) c4126tr.values = true := by
  decide +kernel
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 2) c4126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1562025919362) c4126tl c4126tr (by decide +kernel) c4126tl_closed c4126tr_closed
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 15417356477
noncomputable def c4127tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27558007c5c2ad60003172ab58000c5c0156001f17013a80edc4400000000600002800040c000a03b711273a80edc44
noncomputable def c4127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x275580175e104e676c6ae67399db1ab90156005d78673a9db172d000076c4a040029db172d04ea76c5cb40099db1ab9
noncomputable def c4127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4127tll c4127tlr
noncomputable def c4127trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5580ed8ae2af00002e7aabc0000b9e000a001da896bc000038204ea03dd78673a80f75e101500000e0800000ed896
noncomputable def c4127trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ce6d8ba75c009b62e9d704e6d8ba75eab580076e20170001eeda75c0007bb62ad6001db88000362e997
noncomputable def c4127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703011797166) c4127trl c4127trr
noncomputable def c4127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672101857) c4127tl c4127tr
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6203b40038000), (unpackWindows 11 3 5 0x139d413ace7304e6004e755d56b2ad602ac0028000), c4127t⟩
theorem c4127tll_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127tll.values = true := by
  decide +kernel
theorem c4127tlr_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127tlr.values = true := by
  decide +kernel
theorem c4127tl_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4127tll c4127tlr (by decide +kernel) c4127tll_closed c4127tlr_closed
theorem c4127trl_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127trl.values = true := by
  decide +kernel
theorem c4127trr_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127trr.values = true := by
  decide +kernel
theorem c4127tr_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703011797166) c4127trl c4127trr (by decide +kernel) c4127trl_closed c4127trr_closed
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 2) c4127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672101857) c4127tl c4127tr (by decide +kernel) c4127tl_closed c4127tr_closed
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 16697356477
noncomputable def c4128tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xbfb6dfb2305f5b7ec8c1650078193bbc7c6674f6f1f199d3bbc00163c0057dba15001474522c0000000c0001400080c96f00058f001756e854
noncomputable def c4128tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1476654916500fbe0400000c50100044b1404001b54501eefd5bfab3dbf56feac17dc75b233bbdf6feacf6f7dbfab2fec01e0e4
noncomputable def c4128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 205875145868) c4128tlll c4128tllr
noncomputable def c4128tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x17d6ebbec65bdb7f2edbfbc5dbec45f7176fb1bfb6ebbec7dbc7e7b990057e3f6865bc7e7b990056dfca540171d7295eef1f9ee6401758fda1
noncomputable def c4128tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x25bf58fbf9eefd63efe65bdf8fbf9eef7e3efe7dbdf8fbf9f6fc75cbb4015b7f2f5f6f6dfcbb65bf1d72edeefc75cbb40171d72f5
noncomputable def c4128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 256586019565) c4128tlrl c4128tlrr
noncomputable def c4128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 205823143809) c4128tll c4128tlr
noncomputable def c4128trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xeef007c56bdbc01f15a000d5b54d854801d94696f007c56bb80000f1e0050074488000744b161480001c0af580007029600003c78001f6d536
noncomputable def c4128trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x5f47c75bebe6007e71bdb356eb7e1651f1d6fafec7c75beeec7dbadfbdb1f6eb7ebfe6df8db85a31d636ebfec758dbbbb356eb7e
noncomputable def c4128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 24188019566) c4128trll c4128trlr
noncomputable def c4128trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x595f6dfdebfb7db7f7bddf1d5bcaeec1f1775bdb07c5dd600dc756f2a5df1d5bca9776df6f2bbddb7dbcaf776df6f2bbdf1d5bca
noncomputable def c4128trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2fef5cb7bf17dd72defefedfcb7bf17d7f2defc5975cb7bf0007f2345c0035c8d17165d5b7f7afef56dfde17dd5b7f78595fcb7bf
noncomputable def c4128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 25601433566) c4128trrl c4128trrr
noncomputable def c4128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 901241802) c4128trl c4128trr
noncomputable def c4128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 265203284985) c4128tl c4128tr
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0xc751f16dfd5b7db1d1007000), (unpackWindows 8 2 6 0x17dbfbf6feef96f165005000), c4128t⟩
theorem c4128tlll_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tlll.values = true := by
  decide +kernel
theorem c4128tllr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tllr.values = true := by
  decide +kernel
theorem c4128tll_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 205875145868) c4128tlll c4128tllr (by decide +kernel) c4128tlll_closed c4128tllr_closed
theorem c4128tlrl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tlrl.values = true := by
  decide +kernel
theorem c4128tlrr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tlrr.values = true := by
  decide +kernel
theorem c4128tlr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 256586019565) c4128tlrl c4128tlrr (by decide +kernel) c4128tlrl_closed c4128tlrr_closed
theorem c4128tl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 205823143809) c4128tll c4128tlr (by decide +kernel) c4128tll_closed c4128tlr_closed
theorem c4128trll_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128trll.values = true := by
  decide +kernel
theorem c4128trlr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128trlr.values = true := by
  decide +kernel
theorem c4128trl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 24188019566) c4128trll c4128trlr (by decide +kernel) c4128trll_closed c4128trlr_closed
theorem c4128trrl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128trrl.values = true := by
  decide +kernel
theorem c4128trrr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128trrr.values = true := by
  decide +kernel
theorem c4128trr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 25601433566) c4128trrl c4128trrr (by decide +kernel) c4128trrl_closed c4128trrr_closed
theorem c4128tr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 901241802) c4128trl c4128trr (by decide +kernel) c4128trl_closed c4128trr_closed
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 265203284985) c4128tl c4128tr (by decide +kernel) c4128tl_closed c4128tr_closed
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 23097356477
noncomputable def c4129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280f55d901500000e080001db1281000a76c5cb405580155d92ad60002d500558007b5400000000600002800040c000a03b6d100000003281
noncomputable def c4129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab580076da0000d8ba65c00280076a2015603b62b805b0007ab60001174ce0800000ed8960000739ce080004ce73820000e99ce08abb0000a9e
noncomputable def c4129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1562025919362) c4129tl c4129tr
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45d33b62d8b8076ba6799ce739c0038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4129t⟩
theorem c4129tl_closed : every (GhostNGram.checkLocal c4129M c4129S 2) c4129tl.values = true := by
  decide +kernel
theorem c4129tr_closed : every (GhostNGram.checkLocal c4129M c4129S 2) c4129tr.values = true := by
  decide +kernel
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 2) c4129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1562025919362) c4129tl c4129tr (by decide +kernel) c4129tl_closed c4129tr_closed
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 2617396477
noncomputable def c4130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c4c0313cf33f3cc003c4f0ccfc330300c000c33030fc03033cc
noncomputable def c4130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffdfffc4c0fdf03f43ff1cffc7f3f1ccfc4f3f103fc4fff1
noncomputable def c4130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c4130tll c4130tlr
noncomputable def c4130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8c0fecc3c8f0f2fc3c8c032f00c8fffd0fff73ffdffff430f2
noncomputable def c4130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cfcc03c33cfccf3f33fe3cffbc3fe00ff8c3fe0cffbf3fe
noncomputable def c4130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c4130trl c4130trr
noncomputable def c4130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c4130tl c4130tr
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4130t⟩
theorem c4130tll_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130tll.values = true := by
  decide +kernel
theorem c4130tlr_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130tlr.values = true := by
  decide +kernel
theorem c4130tl_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c4130tll c4130tlr (by decide +kernel) c4130tll_closed c4130tlr_closed
theorem c4130trl_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130trl.values = true := by
  decide +kernel
theorem c4130trr_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130trr.values = true := by
  decide +kernel
theorem c4130tr_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c4130trl c4130trr (by decide +kernel) c4130trl_closed c4130trr_closed
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c4130tl c4130tr (by decide +kernel) c4130tl_closed c4130tr_closed
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 15417396477
noncomputable def c4131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff7f0fd03ff40ff1fc3c433f13c3f400f10cf33f031fc0300030fc0c0300c3c330f0f1
noncomputable def c4131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffff3fe0cff8f3fefc0fcc0fefc3cbc03e0c3cbfffd300cbc0323c3c803fe
noncomputable def c4131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4131tl c4131tr
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4131t⟩
theorem c4131tl_closed : every (GhostNGram.checkLocal c4131M c4131S 2) c4131tl.values = true := by
  decide +kernel
theorem c4131tr_closed : every (GhostNGram.checkLocal c4131M c4131S 2) c4131tr.values = true := by
  decide +kernel
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 2) c4131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4131tl c4131tr (by decide +kernel) c4131tl_closed c4131tr_closed
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 1337436477
noncomputable def c4132tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x9496b00007c5c0024b000edc6c000ab00007c5c0156b00000c5c92d6b00000c5c0496b00007c5c04a5201db1a3c94a5201db1a3c0001201db1a3c0000000000180000050000040c0025201db1a3c00005000edc44
noncomputable def c4132tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xab000175e10496b000175e104a5201dbb5d10001201dbb5d10025201dbb5d194a5201dbb5d10024b01db17ad04a4b01db17ad0000001db128194a4b000edc6c00000000032810000501db17ad94a4b01db17ad
noncomputable def c4132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 81685983976556) c4132tll c4132tlr
noncomputable def c4132trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xab000ed8ae0496b000ed8ae92d7800000b9e00000000ed8960157800000b9e00005000076a2000a8000003822ad780000038204a4b000f75e100005000f75e10024b000f75e194a4b000f75e15ad7800000382
noncomputable def c4132trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x4a523b62f92f94a523b62f92f000123b62f92f92d6b000076e2000003b62f917002523b62f92f04a54000eddc694a54000eddc69497800007bb6000b800007bb60497800007bb600254000eddc60156b000076e2
noncomputable def c4132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2613998701697198) c4132trl c4132trr
noncomputable def c4132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2613998700819937) c4132tl c4132tr
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x1db1000ed0000700000), (unpackWindows 14 4 5 0x94a5204a52002520001294a4b04a4b0024b9496b0496b92d6b0156b000ab0000500000), c4132t⟩
theorem c4132tll_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132tll.values = true := by
  decide +kernel
theorem c4132tlr_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132tlr.values = true := by
  decide +kernel
theorem c4132tl_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 81685983976556) c4132tll c4132tlr (by decide +kernel) c4132tll_closed c4132tlr_closed
theorem c4132trl_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132trl.values = true := by
  decide +kernel
theorem c4132trr_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132trr.values = true := by
  decide +kernel
theorem c4132tr_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2613998701697198) c4132trl c4132trr (by decide +kernel) c4132trl_closed c4132trr_closed
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 3) c4132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2613998700819937) c4132tl c4132tr (by decide +kernel) c4132tl_closed c4132tr_closed
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 3897436477
noncomputable def c4133tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1de9db1c542afa76c71516be9db1c54eafa76c715000e9db1c5400000000600002800040c000a03b711005e9db1c54
noncomputable def c4133tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f5603b71b3ab58007c5c075603b71b16b58000c5c5f7a76c7153bde9db1c542ad600031700558007c5c
noncomputable def c4133tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 815672269908) c4133tllll c4133tlllr
noncomputable def c4133tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xead676c5eb4ab59db17ad5ad676c5eb40029db17adef5603b71b00000003281000076c4a040559db17ad
noncomputable def c4133tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeafa76c5eb4abe9db17ad5afa76c5eb400e9db17ad2f5676c5eb57d59db17adef5676c5eb405e9db17ad
noncomputable def c4133tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 126061582253) c4133tllrl c4133tllrr
noncomputable def c4133tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637859908716) c4133tlll c4133tllr
noncomputable def c4133tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ab5b635ec90156d8d7b24ab5b635ec95ad6d8d7b240003635ec92f7a76c5eb57de9db17adef7a76c5eb4002b635ec9
noncomputable def c4133tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeafad8d7b24abeb635ec95afad8d7b2400eb635ec92f56d8d7b257d5b635ec9ef56d8d7b2405eb635ec9
noncomputable def c4133tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 126087290569) c4133tlrll c4133tlrlr
noncomputable def c4133tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03dd7856b580175e1ead6005d78405580175e12f7ad8d7b257deb635ec9ef7ad8d7b24ab580175e1
noncomputable def c4133tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeafa76ed784abe9dbb5e15afa76ed78400e9dbb5e12f5603dd7857d580f75e1ef5603dd78405e9dbb5e1
noncomputable def c4133tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 126031459809) c4133tlrrl c4133tlrrr
noncomputable def c4133tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128503209673) c4133tlrl c4133tlrr
noncomputable def c4133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128477501357) c4133tll c4133tlr
noncomputable def c4133trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280076a2000003b6258abc0000b9e5af00002e7805400003822f7a76ed7857de9dbb5e1ef7a76ed7856bc0000382
noncomputable def c4133trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x170001eed97d580ed8aeef5603b62b81d580ed8ae2ad603b62b96b580ed8aeead603b62b8bd580ed8ae
noncomputable def c4133trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952204462) c4133trlll c4133trllr
noncomputable def c4133trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5f6476c6af81d91db1abe2f6476c6af96b91db1abe002476c6af80591db1abe2ae476c6afbab91db1abe
noncomputable def c4133trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8be45d6b580076e2ead6001db8bbdc00eddc6077003b7718bdc00eddc65f7003b7718ab580076e2
noncomputable def c4133trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112730757822) c4133trlrl c4133trlrr
noncomputable def c4133trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036195548086) c4133trll c4133trlr
noncomputable def c4133trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeb62f92f2f56d8be4bd7d5b62f92fef56d8be4bfab5b62f92f0156d8be4bcab5b62f92f5ad6d8be4bc1d5b62f92f
noncomputable def c4133trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8be5dd7deb62f92fef7ad8be4bc1deb62f92f2afad8be4bd6beb62f92feafad8be4bcbdeb62f92f
noncomputable def c4133trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25423968559) c4133trrll c4133trrlr
noncomputable def c4133trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef56d8be5dcbd5b62f9775f56d8be5dfab5b62f9770156d8be5dcab5b62f9775ad6d8be5dc1d5b62f977
noncomputable def c4133trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7ad8be5dcbdeb62f9775f7ad8be5dfabeb62f977017ad8be5dcabeb62f9775afad8be5dc1deb62f977
noncomputable def c4133trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3949132151) c4133trrrl c4133trrrr
noncomputable def c4133trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727906679) c4133trrl c4133trrr
noncomputable def c4133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727906607) c4133trl c4133trr
noncomputable def c4133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128477541857) c4133tl c4133tr
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6203b40038000), (unpackWindows 19 3 5 0x1def57de97bd077bd5f56be957d017a0077bd5afab2f560eafab5ad6b2ad602ac0028000), c4133t⟩
theorem c4133tllll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tllll.values = true := by
  decide +kernel
theorem c4133tlllr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlllr.values = true := by
  decide +kernel
theorem c4133tlll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 815672269908) c4133tllll c4133tlllr (by decide +kernel) c4133tllll_closed c4133tlllr_closed
theorem c4133tllrl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tllrl.values = true := by
  decide +kernel
theorem c4133tllrr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tllrr.values = true := by
  decide +kernel
theorem c4133tllr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 126061582253) c4133tllrl c4133tllrr (by decide +kernel) c4133tllrl_closed c4133tllrr_closed
theorem c4133tll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637859908716) c4133tlll c4133tllr (by decide +kernel) c4133tlll_closed c4133tllr_closed
theorem c4133tlrll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlrll.values = true := by
  decide +kernel
theorem c4133tlrlr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlrlr.values = true := by
  decide +kernel
theorem c4133tlrl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 126087290569) c4133tlrll c4133tlrlr (by decide +kernel) c4133tlrll_closed c4133tlrlr_closed
theorem c4133tlrrl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlrrl.values = true := by
  decide +kernel
theorem c4133tlrrr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlrrr.values = true := by
  decide +kernel
theorem c4133tlrr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 126031459809) c4133tlrrl c4133tlrrr (by decide +kernel) c4133tlrrl_closed c4133tlrrr_closed
theorem c4133tlr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128503209673) c4133tlrl c4133tlrr (by decide +kernel) c4133tlrl_closed c4133tlrr_closed
theorem c4133tl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128477501357) c4133tll c4133tlr (by decide +kernel) c4133tll_closed c4133tlr_closed
theorem c4133trlll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trlll.values = true := by
  decide +kernel
theorem c4133trllr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trllr.values = true := by
  decide +kernel
theorem c4133trll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952204462) c4133trlll c4133trllr (by decide +kernel) c4133trlll_closed c4133trllr_closed
theorem c4133trlrl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trlrl.values = true := by
  decide +kernel
theorem c4133trlrr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trlrr.values = true := by
  decide +kernel
theorem c4133trlr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112730757822) c4133trlrl c4133trlrr (by decide +kernel) c4133trlrl_closed c4133trlrr_closed
theorem c4133trl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036195548086) c4133trll c4133trlr (by decide +kernel) c4133trll_closed c4133trlr_closed
theorem c4133trrll_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trrll.values = true := by
  decide +kernel
theorem c4133trrlr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trrlr.values = true := by
  decide +kernel
theorem c4133trrl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25423968559) c4133trrll c4133trrlr (by decide +kernel) c4133trrll_closed c4133trrlr_closed
theorem c4133trrrl_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trrrl.values = true := by
  decide +kernel
theorem c4133trrrr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trrrr.values = true := by
  decide +kernel
theorem c4133trrr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3949132151) c4133trrrl c4133trrrr (by decide +kernel) c4133trrrl_closed c4133trrrr_closed
theorem c4133trr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727906679) c4133trrl c4133trrr (by decide +kernel) c4133trrl_closed c4133trrr_closed
theorem c4133tr_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727906607) c4133trl c4133trr (by decide +kernel) c4133trl_closed c4133trr_closed
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 2) c4133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128477541857) c4133tl c4133tr (by decide +kernel) c4133tl_closed c4133tr_closed
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 7737436477
noncomputable def c4134tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x552e5b95446452c58a136e531d02a962000002c3c5efd8800000b0f00055200007446400002b96e3040300000a00391242c00000000000180000000e5b8c06000000280000040300000adca91242c
noncomputable def c4134tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0xaa58b96ee9a3117bf626dcb780b40aa58b372de02d17bf62cdcb780b462c57800ecd51f18af7ee5ba1449452c588766e531d1fb1621d9b94c7462c57b7426d51f02a9626dcb780b4
noncomputable def c4134tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 142732175550794868) c4134tlll c4134tllr
noncomputable def c4134tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x552e5bad628962bdfb96eb58a240000adca9952490015480003d8a258af7e0000f62890000007222c2804000005488b0a0162bdf80001d13d000000000030a010000037180c28040000a003995249
noncomputable def c4134tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0xaa589b72758c058b15e003bd7ea962c57a136e5bbf58b15e1d9b96efd00002a136e5ba940000a1d9b96ea57ec58a1367d7a654b1621d99f5e997ec5887667d7a658b15edd0a57ea9
noncomputable def c4134tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 93192579648020121) c4134tlrl c4134tlrr
noncomputable def c4134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 106949695141210308) c4134tll c4134tlr
noncomputable def c4134trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0xa00007222200002b96e54888800000dca9116160aa5100000078797bf44000001e1e52c4b0000003809fb12c000000e020aa58b372758c057bf62cdc9d630100144000000380800000003911616
noncomputable def c4134trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x5efd13372dd6a197bf6200007665a62bd5396e8529b97bf446dcb75a860aa511b72dd69582a944cdcb75a56001443372dca8c80052400007324600149396e54c9182a96200007665a
noncomputable def c4134trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89089914645042) c4134trll c4134trlr
noncomputable def c4134trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x1fb1801d9b93ade62c5337426cfb994b18084db93ade7ec602136e4eb794b1801d9b93ade62bd500001deb382a962e5ba136d262bdfb7426dcb1800552003b372c662bdf800ecdcb197bf62e5ba136d2
noncomputable def c4134trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x7ec58b372ddd2fd4b1626dcb774bf7ec589b72ddd2fd4b162cdcb774bf7ec5a3372dd0ba8000006dcb7181752c5a1b72dd0ba9fb1686dcb742ea52c5a3372dd0ba800000cdcb71817
noncomputable def c4134trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 111205430729064166) c4134trrl c4134trrr
noncomputable def c4134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 93655261737670) c4134trl c4134trr
noncomputable def c4134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 106949662943830785) c4134tl c4134tr
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 7 0x1d9b9426dcb372dcdb96e003b372dd0b7426dcb72adca91001c8b96e300000e00000), (unpackWindows 9 3 7 0xc57bf5efd8bf62c54b162154b162c57800aa40000a00000), c4134t⟩
theorem c4134tlll_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tlll.values = true := by
  decide +kernel
theorem c4134tllr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tllr.values = true := by
  decide +kernel
theorem c4134tll_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 142732175550794868) c4134tlll c4134tllr (by decide +kernel) c4134tlll_closed c4134tllr_closed
theorem c4134tlrl_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tlrl.values = true := by
  decide +kernel
theorem c4134tlrr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tlrr.values = true := by
  decide +kernel
theorem c4134tlr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 93192579648020121) c4134tlrl c4134tlrr (by decide +kernel) c4134tlrl_closed c4134tlrr_closed
theorem c4134tl_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 106949695141210308) c4134tll c4134tlr (by decide +kernel) c4134tll_closed c4134tlr_closed
theorem c4134trll_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134trll.values = true := by
  decide +kernel
theorem c4134trlr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134trlr.values = true := by
  decide +kernel
theorem c4134trl_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89089914645042) c4134trll c4134trlr (by decide +kernel) c4134trll_closed c4134trlr_closed
theorem c4134trrl_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134trrl.values = true := by
  decide +kernel
theorem c4134trrr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134trrr.values = true := by
  decide +kernel
theorem c4134trr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 111205430729064166) c4134trrl c4134trrr (by decide +kernel) c4134trrl_closed c4134trrr_closed
theorem c4134tr_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 93655261737670) c4134trl c4134trr (by decide +kernel) c4134trl_closed c4134trr_closed
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 106949662943830785) c4134tl c4134tr (by decide +kernel) c4134tl_closed c4134tr_closed
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 10297436477
noncomputable def c4135tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280f55d901500000e080001db1281000a76c5eb405580155d92ad60002d500558007b5400000000600002800040c000a03b6d100000003281
noncomputable def c4135tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab580076da0000d8be45c00280076a2015603b62b805b0007ab6000117c8e0800000ed8960000739ce0800048e73820000f91ce08abb0000a9e
noncomputable def c4135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1562025919362) c4135tl c4135tr
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45f23b62d8bc076be4791ce739c0038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4135t⟩
theorem c4135tl_closed : every (GhostNGram.checkLocal c4135M c4135S 2) c4135tl.values = true := by
  decide +kernel
theorem c4135tr_closed : every (GhostNGram.checkLocal c4135M c4135S 2) c4135tr.values = true := by
  decide +kernel
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 2) c4135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1562025919362) c4135tl c4135tr (by decide +kernel) c4135tl_closed c4135tr_closed
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
