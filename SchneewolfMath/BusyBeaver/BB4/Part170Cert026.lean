import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1945M : Machine 4 := unpackMachine4 14796933577
noncomputable def c1945tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa980794d4e71a0001232ea9800048c000a01e6aa39c6800018000000000600aa38000180571a000060000066af180
noncomputable def c1945tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39ce007baf02ab801eebc2eae007baf0573801eebc2f75007baf0015401eebc0b75007baf055d401eebc3975007baf0
noncomputable def c1945tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496393464036) c1945tlll c1945tllr
noncomputable def c1945tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x157b8f75ba92aae3dd6ea6eab8f75ba92dee3dd6ea40028f75ba90001578ca040000f357950154000f27405b8f75ba9
noncomputable def c1945tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1543dd6fc55ce0003db5e738000f6d4aae0003db5e5ee3dd6ea55cb8f75ba9e72e3dd6ea6eae0003db5
noncomputable def c1945tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262983396265) c1945tlrl c1945tlrr
noncomputable def c1945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1945tll c1945tlr
noncomputable def c1945trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6af50e57383dd6fc79ce0f75bf1000a0001438aae0f75bf155d43dd6fc6f750f75bf1e5d43dd6fc6eae0f75bf1
noncomputable def c1945trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1543ca793af750009e4ee5d40027938b750009e4ee73800278d8aae0071e36bab801c78d95750009e4e
noncomputable def c1945trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498406755894) c1945trll c1945trlr
noncomputable def c1945trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000383e5ee01ed5595cb807b556e72e01ed55957b807b5562aae01ed55aeab807b5562dee01ed55af7b807b556
noncomputable def c1945trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d4000e7bd57500039efbdd4000e7bd5ce00036c7e7380001a9caae00796a701543cd66fcb7500039ef
noncomputable def c1945trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207803700903) c1945trrl c1945trrr
noncomputable def c1945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562349398) c1945trl c1945trr
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787337403377) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d80791e6b9abc0018000), (unpackWindows 20 3 5 0xe738ae72eae155ce72eae5f97bdef755ee5bdeeab9557016fcbaaf752aea2dd402a80028000), c1945t⟩
theorem c1945tlll_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tlll.values = true := by
  decide +kernel
theorem c1945tllr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tllr.values = true := by
  decide +kernel
theorem c1945tll_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496393464036) c1945tlll c1945tllr (by decide +kernel) c1945tlll_closed c1945tllr_closed
theorem c1945tlrl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tlrl.values = true := by
  decide +kernel
theorem c1945tlrr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tlrr.values = true := by
  decide +kernel
theorem c1945tlr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262983396265) c1945tlrl c1945tlrr (by decide +kernel) c1945tlrl_closed c1945tlrr_closed
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1945tll c1945tlr (by decide +kernel) c1945tll_closed c1945tlr_closed
theorem c1945trll_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trll.values = true := by
  decide +kernel
theorem c1945trlr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trlr.values = true := by
  decide +kernel
theorem c1945trl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498406755894) c1945trll c1945trlr (by decide +kernel) c1945trll_closed c1945trlr_closed
theorem c1945trrl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trrl.values = true := by
  decide +kernel
theorem c1945trrr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trrr.values = true := by
  decide +kernel
theorem c1945trr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207803700903) c1945trrl c1945trrr (by decide +kernel) c1945trrl_closed c1945trrr_closed
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562349398) c1945trl c1945trr (by decide +kernel) c1945trl_closed c1945trr_closed
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787337403377) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 16076933237
noncomputable def c1946tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc3f3f003fc333f0000c330300cfc0f3f0
noncomputable def c1946tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330000cc0030fff0f3fc03ff0cffc3fff0
noncomputable def c1946tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c1946tlll c1946tllr
noncomputable def c1946tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f33c3cc03f3303cc30333c0cc00f30c3cc
noncomputable def c1946tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc400f1c03c4ffccf3f303fcccff33ffcc
noncomputable def c1946tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1946tlrl c1946tlrr
noncomputable def c1946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c1946tll c1946tlr
noncomputable def c1946trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f7fff1cc0f73ff133fc7cff10ffc4fff1
noncomputable def c1946trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff7cffd0fff70ffdcc3f733fd03ff4cffd
noncomputable def c1946trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1946trll c1946trlr
noncomputable def c1946trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3bf3ce0ff3b33ceffff4300e0cf38f3ce
noncomputable def c1946trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0fffff38c033303fcc3ff
noncomputable def c1946trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c1946trrl c1946trrr
noncomputable def c1946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1946trl c1946trr
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1946t⟩
theorem c1946tlll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlll.values = true := by
  decide +kernel
theorem c1946tllr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tllr.values = true := by
  decide +kernel
theorem c1946tll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c1946tlll c1946tllr (by decide +kernel) c1946tlll_closed c1946tllr_closed
theorem c1946tlrl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlrl.values = true := by
  decide +kernel
theorem c1946tlrr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlrr.values = true := by
  decide +kernel
theorem c1946tlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1946tlrl c1946tlrr (by decide +kernel) c1946tlrl_closed c1946tlrr_closed
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c1946tll c1946tlr (by decide +kernel) c1946tll_closed c1946tlr_closed
theorem c1946trll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trll.values = true := by
  decide +kernel
theorem c1946trlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trlr.values = true := by
  decide +kernel
theorem c1946trl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1946trll c1946trlr (by decide +kernel) c1946trll_closed c1946trlr_closed
theorem c1946trrl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trrl.values = true := by
  decide +kernel
theorem c1946trrr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trrr.values = true := by
  decide +kernel
theorem c1946trr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c1946trrl c1946trrr (by decide +kernel) c1946trrl_closed c1946trrr_closed
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1946trl c1946trr (by decide +kernel) c1946trl_closed c1946trr_closed
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 16076933277
noncomputable def c1947tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83540027131aac0077ac0c43001deb014d50009c4c00017abc6000028077aa800000000600aa38000180c40e0000600aac0077ac0
noncomputable def c1947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8620000ee740000ef57950154000ee755880003b9d0001578ca05aa9800048d862000271300550ee9c4c0000000ca07109800048d
noncomputable def c1947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479616273484) c1947tll c1947tlr
noncomputable def c1947trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ab001de098002deaf50e6ab0000209b10c000082656203bd5b861880ef56e101543bd5b854d50ef56e183543bd5b84002800050e
noncomputable def c1947trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158800039df01543bd66fd4d500039df8354000e77d58800003836a9a01dd55b106807755601540000e0e1880000383
noncomputable def c1947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731889759574) c1947trl c1947trr
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695065813) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7abc0018000), (unpackWindows 13 3 5 0x62186ab055621882b10c41ad534aa6c1aa535402a80028000), c1947t⟩
theorem c1947tll_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tll.values = true := by
  decide +kernel
theorem c1947tlr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tlr.values = true := by
  decide +kernel
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479616273484) c1947tll c1947tlr (by decide +kernel) c1947tll_closed c1947tlr_closed
theorem c1947trl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trl.values = true := by
  decide +kernel
theorem c1947trr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trr.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731889759574) c1947trl c1947trr (by decide +kernel) c1947trl_closed c1947trr_closed
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695065813) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 16076933337
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333d03fc7303d33f30cccc30f3000f103fc003f00cfc03330000c330300fcc0c0cc
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff300cc33ce0ff38c0ffcfff733fd03ff40cfd303f730fdcf3f4300e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 16076933397
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f40ff1cc0f4cfcc30f300fcc003c4fff003fc03ff00cfc00030cc0c0f0f03cfc0c0cc
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff03cccc0330cccc3f330cf3b3ffd0c0380ffd0cff733fd0fff43fce
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 16076933437
noncomputable def c1950tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303c3c0f00ff00ffc33ff0fc0c033f0000c330303c0c333f0
noncomputable def c1950tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff0c3fc0cff333fc3c3f3f0fc303f030fccc3f003fc
noncomputable def c1950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c1950tll c1950tlr
noncomputable def c1950trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f4c0fd0c3f730fd003c40ff1cfff0fffcffff3303d
noncomputable def c1950trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc033303fcc3ff0c03833ce03ff4cffdcfff43fce
noncomputable def c1950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1950trl c1950trr
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1950t⟩
theorem c1950tll_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tll.values = true := by
  decide +kernel
theorem c1950tlr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tlr.values = true := by
  decide +kernel
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c1950tll c1950tlr (by decide +kernel) c1950tll_closed c1950tlr_closed
theorem c1950trl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trl.values = true := by
  decide +kernel
theorem c1950trr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trr.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1950trl c1950trr (by decide +kernel) c1950trl_closed c1950trr_closed
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 16076933457
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d303f4cffc003c40ff103fc0c0fc000c330300cfc0c3fc
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc033303fcc3ff0c03833ceccff40ffdcfff43fce
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 16076933477
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15980009ccc2ab201deb0330c8077ac02ab37ab6b00aacb6adac0cc32dab6b0330cdeadac0000b7ab6aa00005eaf180000adab6aa3303800018000000000600aa380001800000dabc6000028077aa8
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa9b6ad4d55660000ee761980003b9d00003bd5e57309800048d000156d5e540550003b9d0000000ca055980ee9ccc86603ba733219855a9ccc015556a733159855a9ccc01543ba733000055e3281
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308544961740) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaacb6ad826000b7abd43b30c8000826000a00014395980ef56e586603bd5b94002b6af50e866156d5b9405555b56e5566156d5b94aa980774d52aa77ab5357309dead4d5cc2601dd3540550ef56e5
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5660000e77e19800039df015556d66fd5980ef59b786603bd66dc0550ef59bf566156d66dc055000038386600000e0caac80778262ab37ab609b30cdead826cc3201de09a19855b59b7
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3508106090534) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3507300783317) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x771deb56d6f57b6afbd5adab40018000), (unpackWindows 7 3 5 0x19864aacc330566002a80028000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308544961740) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3508106090534) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3507300783317) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 16076933537
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1cc0f4c3fc33ff000f103fc03ff0000c330300cfc0c0fc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fce300ccc0ffcfff4300ecc3f733fd03ff433ce
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 16076933597
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f0c3fc0cff00ff0000c330300cfc0c0fc
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdcc0f4c0fdcc3f400f133ff03ffc3fff00ff1
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce3fff4300e0cf383ffdccff4f3fd03ff73ffd
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0cffc0fff33ffcc0ff0cfcc0ff30ffccc3ff
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 17356933217
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a1b17cde80a8680717a06a1a01c5e80002c5f37a0000117ac6000004deb18000000000600a8380001806a0e000060000280717a0
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d4000389d000038bd6540003e6f5950150000e2740000003281000b37cde80a86cdf37a06a1b37cde800003d63281
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1822884312992) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a1b17cd0f8002cdeb40e2a1a01c50f9a86807143e000a0001039a86800040e435038be6d40543e6f9b54350f9be6d4002c5eb40e
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d43e6f6cf0150f9bdabd0d400036c7435038bdb3d0d400003832a1b37cd0f9a86cdf343e01500000e0c0540e2f6af
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1822884312126) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22563453365) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df38be601c5f378e2f9bd717ac0018000), (unpackWindows 6 3 5 0x1a86950d435002a00028000), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1822884312992) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1822884312126) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22563453365) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 18636933257
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ff00f333cc0fc33f000c0c30f0c0ff0
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1956tll c1956tlr
noncomputable def c1956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfceff3b0333038ccecff4ffdfff7cce
noncomputable def c1956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3ff3ff3fff0ffc0fcc3ff0fccff
noncomputable def c1956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1956trl c1956trr
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956trl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956trl.values = true := by
  decide +kernel
theorem c1956trr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956trr.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1956trl c1956trr (by decide +kernel) c1956trl_closed c1956trr_closed
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 18636933277
noncomputable def c1957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10f333cc3f333f03fc3c3000c0c300fc3ff0
noncomputable def c1957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdffc40fd0fc73f13fc70fd
noncomputable def c1957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1957tll c1957tlr
noncomputable def c1957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333f3bfcec0cfcce0f3b0ce30380ce333b3ce
noncomputable def c1957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c1957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1957trl c1957trr
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1957t⟩
theorem c1957tll_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tll.values = true := by
  decide +kernel
theorem c1957tlr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tlr.values = true := by
  decide +kernel
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1957tll c1957tlr (by decide +kernel) c1957tll_closed c1957tlr_closed
theorem c1957trl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957trl.values = true := by
  decide +kernel
theorem c1957trr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957trr.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1957trl c1957trr (by decide +kernel) c1957trl_closed c1957trr_closed
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 18636933377
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xd80f0000d26c2a07000db5dc153550036de3414a5400db78d192950036de342a03c000349b000006d74430081c3c000020315347000003000000000000c0052870000030071c3c00000c0000050036d728
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x140000283800056d744a0e14a8036d765c592a00db5d97154d8036d765c4a54d0000db1d3553400036c7400000db5d115000000003140400005d10c5010052800036c76071c0000db3d
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237614774278000) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x52800001c0ca54d000007033553436de8158a8190036ca5e3606400db2978014a0db7a0568192836de815992a000349c3e36070000870f852a000349c3e54d8000d270f8a54d0db7a056
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x64a8000db3ded53600036cf7b81928000355bca54d0000d56f14a8000db3deca81c0000cf4b3607000033d2e071c00000f2364a540000343d535500000d0f0052836d7551c52950036cd5f
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 234526689199875) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184838212688958) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xdb0db5db5d10000c0000), (unpackWindows 17 3 6 0x1536064a8052a036070a81c81c70d8192a065535564a54529535534a54d81928014a000140000), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237614774278000) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 234526689199875) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184838212688958) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 18636933457
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff00ff33fc0fc33f000c0c30f0c0ff0
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfceff3b0333038ccecff4ffdfff7cce
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3ff3ff3fff0ffc0fcc3ff0fccff
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 18636933477
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff00ff33fc0fc33f000c0c30f0c0ff0
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfceff3b0333038ccecff4ffdfff7cce
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3ff3ff3fff0ffc0fcc3ff0fccff
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 18636933577
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812a2201d6eb22b88075bacc36201d6eb0000566f18000000000600a8380001808ace000060000280759a0
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11158eb7c46000a0001038002d66f40e01503adf1197158003a9d00003acde540540003a9d4456000ea75b158003a9d
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81670785) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30d8800058f5c560000e0db1580003838ae2000163db868eb7c466c563adf1191868eb7c465e1a3adf1180540000383
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc37001d5b7ca8c00756df8af001d5b7d78680038d72a2201d573d11580038d7461a000e35db8680038d7
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22563993791) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586334760006) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x751d6759bc0018000), (unpackWindows 15 3 5 0x186e22bc1518c36315c4a88b70d5e1a8c35b15ae2b445602a00028000), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81670785) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22563993791) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586334760006) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 21196933217
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffc3fce0c03833ce300ccc0fd003c40ff103fc00030cc0c033f00ffc00ffd
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 22476933257
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf33ff00f333f000c0c300fc0ff0
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1ff300f1c3c7cf1
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1963tll c1963tlr
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fffcef338fcec0cfc0efff4c0ecff40fdc3f43fd3ff4cce
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 22476933277
noncomputable def c1964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcccfc0ff000c0c300fc3ff0
noncomputable def c1964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3fc7ff103f43f1c3c4cf1f3c73f1
noncomputable def c1964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1964tll c1964tlr
noncomputable def c1964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b0ce333bcce303bc0ecff4ffdfff40ce
noncomputable def c1964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfcec0cf03f
noncomputable def c1964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1964trl c1964trr
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tll_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tll.values = true := by
  decide +kernel
theorem c1964tlr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tlr.values = true := by
  decide +kernel
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1964tll c1964tlr (by decide +kernel) c1964tll_closed c1964tlr_closed
theorem c1964trl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964trl.values = true := by
  decide +kernel
theorem c1964trr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964trr.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1964trl c1964trr (by decide +kernel) c1964trl_closed c1964trr_closed
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
