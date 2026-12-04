import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1304M : Machine 4 := unpackMachine4 872969397
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8333c0c8cf23fc8c0103040cc00c0cf00f303cd
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1064969397
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03333f03fc300c03c30f000c3030ccc0cf0
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c13c040c10f333cc30070c1
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb332c3cb3f2cf34fcd3c34ccd0f37032
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3f83fe0cfb33e03fb3fe
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 1192969397
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03333f03fc300cc3c0cf000c3030ccc03f0
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c13c040c10f333cc30070c1
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f80f2c3c8cf23f3703233343cdcf37332
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333c3f83fe0cfb33e03fb3fe
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1256969397
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0333300c8003e033cc30010030400cc000c030f00333003cd
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1320969497
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c0fc0c83cdcf3403ec304c010304cf000c303003f0cc1
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 2600969497
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c130040c1c304cf003f00f000c3030c3c3001
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe303c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 3880969497
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703200f8c0100c0cf003f00c1
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 9000969497
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cdc0c803e30040c100c0cf003f000d
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 10280969497
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703200f8c0100c0cf003f00c1
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 15400969497
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff03200f8fcd0f373cdff340c13007c0103f003033c3cf0c3f30c1
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 16680969497
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfc30040fc00c0cf0f3c30fc
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c803e30fffcd0f373cd3f37032
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 20520969497
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f3703200f8c0100c0cf003f00c1
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 23080969497
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040fc00c303033c0c01
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f803e0f373cdc0cb03e
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 424969597
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0f0cf0cfc0ff0ccc0f3000c30300cc30f0
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc13f04f0103070c10ff33fcccf00fcc3f0c01
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1317tll c1317tlr
noncomputable def c1317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfc8fcdc0cb33233343cd3c340cdc3373cd
noncomputable def c1317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3c3fb3fec0f833eccf80c3
noncomputable def c1317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1317trl c1317trr
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317trl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trl.values = true := by
  decide +kernel
theorem c1317trr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trr.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1317trl c1317trr (by decide +kernel) c1317trl_closed c1317trr_closed
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 552969597
noncomputable def c1318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c03f33f03fc303c03c30f000c3030ccc0cf0
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c13c040c10ff33fc30070c1
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1318tll c1318tlr
noncomputable def c1318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200fb3323ccb0f23f3703233343cdcf34332
noncomputable def c1318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3c3f83fe0cfb33e03fb3fe
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1318t⟩
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tll.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tlr.values = true := by
  decide +kernel
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318trl.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318trr.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 616969597
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f343c0103ff030010fc0400fc033f03cf0000c030f00ffc003fc
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c0fc30000c0c0303c0ccff2000f8cf32300c8cc3230fc80c3e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 1064969597
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ff0c0f03f000c303033c33f0
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10ff33fc30070c1
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1320tll c1320tlr
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe33cf03ec0c803ecf34c0d33343cd3f340fe
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1192969597
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc3fc303c03f03f000c303033c33f0
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cff0c010304cc1
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0fcb3f23fc8fcd33343cdcf37032
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8cf3
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1256969597
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3cdc0c803e0ff0c0100c0cf003f00c1
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1320993237
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000300c1
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1320993337
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000300c1
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 1320993437
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f3703200f8c010304cf000c0c3000f00cd
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 1320993457
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000f00c1
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1320993477
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c100f00fc00c0cf0f3c30fc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00f8c3e033f032cf34fcdff34c32
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 1320993557
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200f8c0100c0cf000f00c1
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 1320993577
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff070fc133f04c0c10030700c103f04003cc0fc0c3f0cc3c00030c00c030f000fc03001
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033cc00f0033f03fec00f803fe30ffb00f2300c800f2c0f3430cdcc33403cd30f34003e
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 2664993217
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f03200f8003030400d00c0cf030043cd
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 3304993217
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100343c103070c1cf04cf000040f000c0c30c3c0c01
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03303fb0fec0cc032c0c83cd03370cdcf3403e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 3880993217
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f03200f80c100c0cf030043cd
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5224993217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f03043cd00c0cf03007032
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 5864993217
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cfc0c803e00cc0c10334cf000c0c3030043cd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 6312993217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f340fc10c33403cd0cfc03001000c030f000fc000c1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c000f3003c00cf00ff80033003c8c0f2000fb0033
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 7720993217
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c10c3c330f0000c0033030cc03001
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033c033e30cf800cf300c8003ecf30403cd30f34c03e
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 9000993217
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00ff8c00f003c803cd300c8003e03f0403010030403f0000c030f00c00430cd
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 10408993217
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300010c0073cf0333c03cf00000730f0033c300f0000c000f00c3c30cf0
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc37030dc0034300dcc03433c1ccf0703c1c030403c130f04000d
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fe303f8003ec0cc8c332003f80032300cb03cdccc3403cd30f340332
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0ccf3330c00cfc033c00c33030c0003c33f8ccfe3000c0cc3
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 10472993217
noncomputable def c1339tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c030430010f3c33cf0cc0040cf0c33c030f0000c0c0f0cc3c0ccf0
noncomputable def c1339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc37330dccf04300dcc03703c130f073cc1cc3043cc100f0433c1
noncomputable def c1339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1339tll c1339tlr
noncomputable def c1339trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf8c33e000fb003e300f80332c0ccb0032c0f34c3cd300c8c332
noncomputable def c1339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0ccf3330c00cfc033cccfe3000c0cfec03f8c0fec33f8c0c3
noncomputable def c1339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1339trl c1339trr
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1339t⟩
theorem c1339tll_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tll.values = true := by
  decide +kernel
theorem c1339tlr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tlr.values = true := by
  decide +kernel
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1339tll c1339tlr (by decide +kernel) c1339tll_closed c1339tlr_closed
theorem c1339trl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trl.values = true := by
  decide +kernel
theorem c1339trr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trr.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1339trl c1339trr (by decide +kernel) c1339trl_closed c1339trr_closed
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 10536993217
noncomputable def c1340tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0ccfc03cf0c33c0ccf0cf3c030f0cc3c300f0000c000f0303c00cf0
noncomputable def c1340tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c100f0703c130f043f01003043c01cffc030010cc0700c1
noncomputable def c1340tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1340tlll c1340tllr
noncomputable def c1340tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f370fcd00f3703cd30f37330d0fc373c0dcc0343c0d0cc373f0d
noncomputable def c1340tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc8cf32c0cc8c33203ccb0c32330c8c032000cb0032030c80332
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1340tlrl c1340tlrr
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1340tll c1340tlr
noncomputable def c1340trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f80003303f80cfec33f80c3e003f8cff2333c8c3f2000fb00fe
noncomputable def c1340trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f00c303c0f0f0333c0c0303c0c0f0c033000c0c033300cc303
noncomputable def c1340trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1340trll c1340trlr
noncomputable def c1340trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003c0c0fc3f0ccfc30003f03c330f0cccc30330f0cc300f0c0fc3
noncomputable def c1340trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3f0fcfc333c03cfc0f3c00cfc033c0f0f00c3f030fc3c3c0ccf
noncomputable def c1340trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199695) c1340trrl c1340trrr
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x330ccc00), c1340t⟩
theorem c1340tlll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlll.values = true := by
  decide +kernel
theorem c1340tllr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tllr.values = true := by
  decide +kernel
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1340tlll c1340tllr (by decide +kernel) c1340tlll_closed c1340tllr_closed
theorem c1340tlrl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlrl.values = true := by
  decide +kernel
theorem c1340tlrr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlrr.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1340tlrl c1340tlrr (by decide +kernel) c1340tlrl_closed c1340tlrr_closed
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trll.values = true := by
  decide +kernel
theorem c1340trlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trlr.values = true := by
  decide +kernel
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1340trll c1340trlr (by decide +kernel) c1340trll_closed c1340trlr_closed
theorem c1340trrl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trrl.values = true := by
  decide +kernel
theorem c1340trrr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trrr.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199695) c1340trrl c1340trrr (by decide +kernel) c1340trrl_closed c1340trrr_closed
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 10664993217
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00433010ffc03cf00cfc030010c3c03f30003c03c30000c030300ccc00cf0
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032030c80fcd0333403cd000c8330d0fc34300d0030403c10f03400cd
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1341tll c1341tlr
noncomputable def c1341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000ccc03003f8003e030f80cfe30fc8c0f2333c80f3200cc8c33233cc8cff2
noncomputable def c1341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf00c3c0f0f0333ccfc30003cccc333c0cc0c330f0c0c0f
noncomputable def c1341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c1341trl c1341trr
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341trl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trl.values = true := by
  decide +kernel
theorem c1341trr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trr.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c1341trl c1341trr (by decide +kernel) c1341trl_closed c1341trr_closed
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 10728993217
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0430010cc0433f0000c030f0033c03ff0
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80fcd300c83f0d00f04300d0cc3403cd
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1342tll c1342tlr
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3ccfc33330cc3c30033cc003003f80cfe33fc8c0f2333c8c3f2000f8c0c3
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 10856993217
noncomputable def c1343tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f0433010c0043c010fc043cf00cfc030f0000c000f0033c03ff0
noncomputable def c1343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8cf32330c8033230cc80fcd000c83f0d0f034330d00f34c032
noncomputable def c1343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1343tll c1343tlr
noncomputable def c1343trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc3033000c30033300c0c3e003f8cff2333c8c3f2000f80cfe
noncomputable def c1343trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0303c00cf0333cc3c333f0cc0c333c0c3f033330c000f
noncomputable def c1343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c1343trl c1343trr
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1343t⟩
theorem c1343tll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tll.values = true := by
  decide +kernel
theorem c1343tlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlr.values = true := by
  decide +kernel
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1343tll c1343tlr (by decide +kernel) c1343tll_closed c1343tlr_closed
theorem c1343trl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trl.values = true := by
  decide +kernel
theorem c1343trr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trr.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c1343trl c1343trr (by decide +kernel) c1343trl_closed c1343trr_closed
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 11048993217
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc37330d0c03400c100f07300d0c0043cf0cf3c330f0000c030f0033c33001
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f0ccf0033cc0f3333cf00cf033f8003e003f8033230f34c03230cc8c033
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 11176993217
noncomputable def c1345tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x22659000076e8000893f5517c800089ef5517c80000054551690000000000018000089000076900000001d516900008901d517c8
noncomputable def c1345tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4000edb25000003aa2d201000008aa2d20100089000002012265901fbd6e8226593f7bd6e822659ef7bd6e80000000003201
noncomputable def c1345tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 605113648404200) c1345tlll c1345tllr
noncomputable def c1345tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x226593f7aad5122659000ead512265901faad5100089eaa2a94500004eaa2fb2500089000ea945000893aa2a9452265900000d51
noncomputable def c1345tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4cb3a00007eaa4cb3a00000382000040000048e01132ef7adb6501132000edb650113201fadb65011323f7adb650112400000382
noncomputable def c1345tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 605117665160529) c1345tlrl c1345tlrr
noncomputable def c1345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18163628837) c1345tll c1345tlr
noncomputable def c1345trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x43aa2a8da00004000ea8da01132000ea8da0000401d514b64cb3a01fbdeaa4cb3a3f7bdeaa4cb3aef7bdeaa00004545514b6
noncomputable def c1345trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2265f00000a1f011323f554cfe01132ef554cfe0113200014cfe0113201faa8da011323f7aa8da01132ef7aa8da0113201d54cfe
noncomputable def c1345trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21116397786) c1345trll c1345trlr
noncomputable def c1345trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2265fef7aaa472265f01faaa472265f3f7aaa4700096ef55153f0009601d5153f000963f55153f2265f000eaa47226563f7bd53722656000fd5372265601fbd53700096000075370113201d51fab011323f551fab01132ef551fab226560000753722656ef7bd537
noncomputable def c1345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18906446069675) c1345trl c1345trr
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1349349876424362) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0xef7bd3f7bd01fbd000fdef5513f5515455101d51ef7aa3f7aa01faaeaa2a3aa2a000ea0000700000), (unpackWindows 5 4 5 0x2265901132000890000400000), c1345t⟩
theorem c1345tlll_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlll.values = true := by
  decide +kernel
theorem c1345tllr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tllr.values = true := by
  decide +kernel
theorem c1345tll_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 605113648404200) c1345tlll c1345tllr (by decide +kernel) c1345tlll_closed c1345tllr_closed
theorem c1345tlrl_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlrl.values = true := by
  decide +kernel
theorem c1345tlrr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlrr.values = true := by
  decide +kernel
theorem c1345tlr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 605117665160529) c1345tlrl c1345tlrr (by decide +kernel) c1345tlrl_closed c1345tlrr_closed
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18163628837) c1345tll c1345tlr (by decide +kernel) c1345tll_closed c1345tlr_closed
theorem c1345trll_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trll.values = true := by
  decide +kernel
theorem c1345trlr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trlr.values = true := by
  decide +kernel
theorem c1345trl_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21116397786) c1345trll c1345trlr (by decide +kernel) c1345trll_closed c1345trlr_closed
theorem c1345trr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345trr.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18906446069675) c1345trl c1345trr (by decide +kernel) c1345trl_closed c1345trr_closed
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 3) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1349349876424362) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 11304993217
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34c0320fc34300d0cc3403cd003043ff00c0040cf0000c030f00cfc003c1
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf30fcccff30333cc033303cc00fe03cc8003e033f8ccf3
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 11368993217
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1cf3c03001cc0040cf0000c030f0cc3c03cf0
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc37300d0cc3733c1cc30403c10cf04300d
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8c03e003f8c33230f34c03200cc8003e
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333f00cf0333cccf3333f8c033303cc00cf
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 11496993217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc8003e300c83f0d00f3403320c03400c100f040cf0000c030f00c004330d
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf33fcc3ff30333cccf330fccc0f3033f8c0330c3cc33f3
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 11624993217
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3043c1cf04c0100c00f033c00c1
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c303cc0c0fecf3703200fb003
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 11944993217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34c0320030433010fc0403cd0c00433f00ffc030f0000c00c300f3c03c01
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c030303c0c0ccf000f8c3f233fc8c0f230cc8cf32333c80c3e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 12264993217
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c803e0ccc0c100c0cf030043cd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 12584993217
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34c0320fc34300d0cc3403cd003043ff00c0040cf0000c030f00cfc003c1
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf30fcccff30333c0f33303ccc033003f80cfe00cccccf3
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 14120993237
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f80ffc0c83cdcf3403ec304c010304cf000c30303030cc1
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 14120993277
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3703200f8c0100c0cf030300c1
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 14120993337
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cdc0c803e3030c0100c0cf000300c1
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 14120993377
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3703200f8c0100c0cf030300c1
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 14120993397
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f3703200f8c010304cf000c0c3030300cd
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 14120993437
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30040c1c304cf000c0c30f0c0c3c
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03fc0ff03233343cdcf3403e
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 14120993457
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03e03fffcdcf34fcdc0cb0c1f0040c130f003033c3cf030043cd
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 14120993477
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c130f0cfc00c0cf0f3c3cfc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fbc3e03ff032cf34fcdff37c32
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 14120993537
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c00fc303f030fc030f0000c03030cc0c330f0
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff070fc133f0700c1c03f03001003040fc1
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f3703cd30f3430cd0033700cd3033730cd
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fcc03f003fc003f00ffb03fe30ffb003f
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 14120993557
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f3703200f8c010304cf000c0c3030f00cd
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 14120993597
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3703200f8c0100c0cf030f00c1
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 15464993217
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ffcf3703200fb0c13034c0100c0cf003043cd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 16104993217
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03300ff0320f373cd00f80cdc304c0d300403030c0cf003070cd
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 16680993217
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03ff0323f37fcd00f83cd03070c1300403033c3cf0f0073cd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 18024993217
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c13307cc1f3c0c0100c303033c00c1
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fc03e3f37fcdc0cb03e
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 18472993217
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03070c10f34c0100c0cf0f3c3c01
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcc3eff3703200fbc3e
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 18664993217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c13337ccdf3c0c0100c3c3033c00c1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ff00f8c333f37fcdc0cbc33
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 20520993217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f003fc003e00f34c03200ff800c103f0403f0000c030f00c00430cd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21864993217
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03fb003c0c83cdcf3403ecf070c10f04c0100c0cf00304c0d
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 22504993217
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3043c1cf04c0100c0c3033c00c1
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03fb03300ff032c3343cdcf3403e
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 23080993237
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd0cf340fc10c00400c10c33400cc00f300ff0000c030f0000300fcc
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc00ff03ff8c03f303fc3ff2000f803f2300c830f20cfc803fe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 23080993257
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c80fcd0ff3403cd0033430cd0cf3400c103f30300103fc000300c3c003f000f300fc1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff300fc00ff00ffc0ffe000f803fe03fc830f200fc833f20ffc8003f
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 23080993297
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c830f20cf3430cd00f343fcd003040fcc0c0040ff0000c030f000f300fc1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff003fcc0ff30ffc03fe03ff83ff20cfc80ff2000f8c03f
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 23080993357
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff3430cd003040fc100f340fcc0c0040ff0000c030f000f300f01
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc00ff03ff8c03f303fc3ff2000f833f20c3c803f203fc803fe
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 23080993437
noncomputable def c1377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff030fc3c3f3f0fc03fc0f03c000c3f0300c3c3f03c
noncomputable def c1377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3343001003040fc10fff0fffc3cff3f3fc03ff3fffc
noncomputable def c1377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1377tll c1377tlr
noncomputable def c1377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8f0f2fc3c803f20ff34c032fc33403cd0cf3430f2
noncomputable def c1377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff003fcc0ff30ffcc03f000f803fe03ffbc03f
noncomputable def c1377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1377trl c1377trr
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1377t⟩
theorem c1377tll_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tll.values = true := by
  decide +kernel
theorem c1377tlr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tlr.values = true := by
  decide +kernel
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1377tll c1377tlr (by decide +kernel) c1377tll_closed c1377tlr_closed
theorem c1377trl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377trl.values = true := by
  decide +kernel
theorem c1377trr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377trr.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1377trl c1377trr (by decide +kernel) c1377trl_closed c1377trr_closed
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 23080993457
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd03f0430cd00f340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff833f20c3c803f20ffc80ffe
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 23080993497
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c830f20cf3430cd00f343fcd003040ffc0c0040ff0000c030f000ff00fc1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfff0fffcc3ff303fc30ff0cffc0ffe300fc003e0cfc83ff200ff800ff
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 23080993537
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd03f0430cd00f340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff833f20c3c803f20ffc80ffe
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 23080993557
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd03f0430cd00f340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff833f20c3c803f20ffc80ffe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 23080993577
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcd300c803cd03f0430cd0cf340ffc0c0040ff0000c030f000ff000c1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300fc00ff303fc003e00ff80ff200fc833f20ffc80ffe
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 2) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 24744993217
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00400c1cc3c33f300c3c0300103cc03330cccc33030000c0303000cc03f30
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3333400cdccc373f0d3033433c1ccf043cc1cc3040cc1cf307300d
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33030cccfe33cf8c0fe3000c033e30cf8003e30f34c032300f80f3e
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffc33fc00ff03cff0f3fc03ff003f00cfcc3c33330c03c3000ff033f
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 25512993217
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c80ff200f3433cd0ff3400c103f040ff0000c030f00c00430cd
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc03f003fcc0ff00fcc33f300ff80ffe0c3cc3ff3
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 105009297
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b92000247400200edb250000000c8040448000201a612000080400036cd201525c004a8900001db6690225c004a890044800769000000000601d480000180a612001da412ea1db66e0
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b9476d92d92ea000084b525c001d2d9d4c000048e225c001d2d80021db64b6c2480000e09ca480ed75922480000e0949736cd5514ba8000f10489736cd551011203b5d64002000048e
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013266893605) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 10 3 5 0x1d4c25d4525c44b92e55309729202240020000), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013266893605) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 297009297
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012a2c000000006000458007690000076d9a400458000201
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea000084b8210000100e90400004037520000100c0021db65b622c80000e08002000058e22dc001d6d90840000403
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd4752045b8045d208821084200020000), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 553009297
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c30cf03fc000c3cc00f000c0330ccc30f0
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03373c13f04c0dc304cc13004f0103043c1
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f8332cccb0f23f3403233343cdcf37032
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c3c3f83fe0cfb33e03fb3fe
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 745009297
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13049db86c0011276e1b012e49db86c04b9386e1ae20980014b24011386e1ae1304e1b86b822600052c900001db8690000186e1a4004480076900000000060216980001804c12001da41c980014b24
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2370dc25726003b709609800edc25000803b7094000370d2014c12000287489800edc254c120000806098007a5d801120000804898007a5d84b9386e1b01304e1b86c0726001e97600000003201
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18490296000) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89200003824c12dc361852e480038694c1203b618530b0003d4d011203b6184044b70d8614b923d2dd06098370dc2501123d2dd04898370dc25725cdc37096097370dc257260dc370953048f4b741
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x826186e12d930b00009d3000986e12d88981db84b6826076e12d889861b84b68260001d2da097007a4ae2260001d2d8897007a4ae00080001239c98000048e725c01e92b80021db84b6
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238214833026) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590347295781) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf586e0edc370d01da001c0018000), (unpackWindows 12 3 5 0x4c2d04c1c981130825ce4b889726094b9202240020000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18490296000) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238214833026) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590347295781) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
