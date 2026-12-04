import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2329M : Machine 4 := unpackMachine4 1307475257
noncomputable def c2329tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d557dab00003dab6ac004d4f7dab001350df6ac0000ef7dab00003d5f6ac004f201dab000038003790000efb42b00135000040c0000000060153500001809a9a0001e400038df6ac0
noncomputable def c2329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56d599d9aa6000eca40005a1599d0000000c804000006f99d0000fb566741355aaf7d804d4fb55f601353def7d804d401bdf601350def7d804d557bdf626a40000201
noncomputable def c2329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694286686168) c2329tll c2329tlr
noncomputable def c2329trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13500046a200263b432a80003ed038200000190e080005a1038200015b40e08009bed5b2904d4003e6d4009d5efb29002637beca4009bdefb2900276abeca40098ed59e5
noncomputable def c2329trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9d5f655700276ad955c0098df65570026fb4155c13980765570026f7d955c0005ab684e9aa600014fc0003df684e04d401da1380098df684e000157da138009800353f
noncomputable def c2329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65865806) c2329trl c2329trr
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84154972969) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d5b55f67bec37d803b3ed57da16abeaf7bdef1bde01bc0018000), (unpackWindows 5 3 5 0x2739aa6004c1350000), c2329t⟩
theorem c2329tll_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tll.values = true := by
  decide +kernel
theorem c2329tlr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tlr.values = true := by
  decide +kernel
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694286686168) c2329tll c2329tlr (by decide +kernel) c2329tll_closed c2329tlr_closed
theorem c2329trl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329trl.values = true := by
  decide +kernel
theorem c2329trr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329trr.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65865806) c2329trl c2329trr (by decide +kernel) c2329trl_closed c2329trr_closed
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84154972969) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 1317075257
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdf3070c133040fd0007cf0c030c3000c303033c00c1
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcfb33e3cf8c0ffccb3323ccb032fff40320cc833e
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 1320275257
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdf3070c133040fd0007cf0c030c3000c303033c00c1
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcfb33e3cf8c0ffccb3323ccb032fff40320cc833e
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 1323475257
noncomputable def c2332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00700cf030001f0c0cf000c303030c3cf0
noncomputable def c2332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc304cc1f3070fd
noncomputable def c2332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2332tll c2332tlr
noncomputable def c2332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32fff4032c0cbc32
noncomputable def c2332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cf3ef3c833eccfbf3e
noncomputable def c2332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2332trl c2332trr
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tll_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tll.values = true := by
  decide +kernel
theorem c2332tlr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tlr.values = true := by
  decide +kernel
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2332tll c2332tlr (by decide +kernel) c2332tll_closed c2332tlr_closed
theorem c2332trl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332trl.values = true := by
  decide +kernel
theorem c2332trr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332trr.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2332trl c2332trr (by decide +kernel) c2332trl_closed c2332trr_closed
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 1333075257
noncomputable def c2333tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aae3e576a2eab8f95da89aa63e576a2ea98f95da8002e3e576a2ea68000790000e000de40175000040c00000000601575000018055d400010300098f95da8
noncomputable def c2333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d401beed400072bb9cd05d4003eed5575000fbb504d401beed4000006fb9d9aae000f8a6ea4000020104d401f3151535007cc540000000c806eab8003e29
noncomputable def c2333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656034633664) c2333tll c2333tlr
noncomputable def c2333trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d40011a8957500046a255d5caee7766ac000387100000190e0813572bb9dd54d5caee77557572bb9cd54d5caee73417572bb9cd0001caee77417572bb9dd
noncomputable def c2333trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a98f9556fbaa63e555bc00b800353f9aae000d4fc0098f9556f04d401c1b8953500706e254d401f2b78175007cade55d401f2b7aeab800053f
noncomputable def c2333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82947066590) c2333trl c2333trr
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83066862029) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf83e540018000), (unpackWindows 11 3 5 0x1755e6ab8017baa7354c009aaea05d4a9a81350000), c2333t⟩
theorem c2333tll_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tll.values = true := by
  decide +kernel
theorem c2333tlr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tlr.values = true := by
  decide +kernel
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656034633664) c2333tll c2333tlr (by decide +kernel) c2333tll_closed c2333tlr_closed
theorem c2333trl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trl.values = true := by
  decide +kernel
theorem c2333trr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333trr.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82947066590) c2333trl c2333trr (by decide +kernel) c2333trl_closed c2333trr_closed
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83066862029) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 1336275257
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10c30730c100304c30cc000700c1cf3c330f00f3c33030000c0c0300c3c0c00c
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccfcc33c3ccfcc03c033e30cf830cf00cc8c3fd300c8c0fd0f3073cc100ff4c332
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 1339475257
noncomputable def c2335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc30c00cf0030330c0c3c0f0f0000c0c030cc0c3f0f0
noncomputable def c2335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff4c0fdf03f403fdf030430c1c000400c13030730c1
noncomputable def c2335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2335tll c2335tlr
noncomputable def c2335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cb33323cccbf332f00c803323cff7f3fd300c83332
noncomputable def c2335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33f300f0c33cf0cf00cf8c33ecf3c8fcf2ff3cbc33e
noncomputable def c2335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2335trl c2335trr
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2335t⟩
theorem c2335tll_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tll.values = true := by
  decide +kernel
theorem c2335tlr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tlr.values = true := by
  decide +kernel
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2335tll c2335tlr (by decide +kernel) c2335tll_closed c2335tlr_closed
theorem c2335trl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335trl.values = true := by
  decide +kernel
theorem c2335trr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335trr.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2335trl c2335trr (by decide +kernel) c2335trl_closed c2335trr_closed
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 1288275277
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f4cc1f3070fd0307cf0c030c3000c303033c30c1
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ecc38f0e303cf32fcc8332fff4032ccc830e
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 1320275277
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f4cc1f3070fd0307cf0c030c3000c303033c30c1
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3eccf8f3e303cf32fcc8332fff4032ccc833e
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 1345875297
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff700c00c0cf0f3c00c1
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c003333cf32fff4332cccbf32
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 1537875297
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff700c00c0cf0f3c00c1
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c003333cf32fff4332cccbf32
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 1857875297
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c33f00033000c30030030403fd000c030f0300300332
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 2177875297
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff700c00c0cf0f3c00c1
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333ff320ccb3323cc8033
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 2369875297
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff700c00c0cf0f3c00c1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c033333cf32fff4332cccbf32
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 2433875297
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3043fdcff4c0cf033cf000c0cf0c0300c1
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf200cf03303cb0f2ccc8f32fcc8cf2
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 2497875297
noncomputable def c2344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc003300c0330ff000c0cf0f3c3ff0
noncomputable def c2344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff43fdcf300c1c3073fd
noncomputable def c2344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2344tll c2344tlr
noncomputable def c2344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc0f33ccbf3200cf0f3
noncomputable def c2344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf003c0cf333c3cf
noncomputable def c2344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2344trl c2344trr
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344tll_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tll.values = true := by
  decide +kernel
theorem c2344tlr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tlr.values = true := by
  decide +kernel
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2344tll c2344tlr (by decide +kernel) c2344tll_closed c2344tlr_closed
theorem c2344trl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344trl.values = true := by
  decide +kernel
theorem c2344trr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344trr.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2344trl c2344trr (by decide +kernel) c2344trl_closed c2344trr_closed
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 1304275337
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3300ccfc0ff0cc30f30c3c0c3000c3030ccc0cf0
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0c38c0f3c3c3fd00c8fc10304cc103f4332
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 1301075357
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43320038c0100c0cf0c0300c1
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 1304275357
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf30001cc30ff0c0330cc33c0f30c3c0c3000c3030ccc33f0
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c00e0c38f0f00c80fd0ff4cc13c040c13f04332
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 1333075357
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3330cc330ff000c00f033c300c
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c03e333c3fd3c040c10f04332
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 1310675377
noncomputable def c2349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c00f303fcc00330000c3c0303c0c0f330
noncomputable def c2349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304c30c33c33cff0f33c03cf0f0fc0c00c
noncomputable def c2349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c2349tll c2349tlr
noncomputable def c2349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c803fd0c0c830fd03304f3c13ff043cfd
noncomputable def c2349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff0f0c33c0c0f0cc383f0e3c03cf30f
noncomputable def c2349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2349trl c2349trr
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2349t⟩
theorem c2349tll_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tll.values = true := by
  decide +kernel
theorem c2349tlr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tlr.values = true := by
  decide +kernel
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c2349tll c2349tlr (by decide +kernel) c2349tll_closed c2349tlr_closed
theorem c2349trl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349trl.values = true := by
  decide +kernel
theorem c2349trr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349trr.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2349trl c2349trr (by decide +kernel) c2349trl_closed c2349trr_closed
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 1537875397
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc0300c100c0cf0f3c30c1
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc03333c003ccc8f32fccb003
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 1665875397
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c332000cc03c0300c100c0cf000303fd
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 1729875397
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4332300c0c100c0cf0c03003d
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 1857875397
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc8c03003c0c100c0cf0c0303fd
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 2177875397
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc8c33f0cc0c100c0cf0c0303fd
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 2305875397
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccc300ccc330ff000c00f033c300c
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333cc330f043fd0cc8333
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 2497875397
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30730cc3333cc003300c00c0cf03fc030c
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fcc0cf333cf330cc803330cc0f3
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 1304275437
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1683e67400056d0201000001be674000000320104d5685ab001355ab6ac000010b40804003d6d0790000e3b41e40003c2d079004d4000123000000001809a9200006014d50000180000e000de401350076ac0
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9d6d053f00263b414fc009c2d053f9a9a000143c0005a1684e00016ada138009800353f00016810e08009d6d5b2900000190e080098ed5b299a9a000eca40098ed0b2900270b56ca41350076836
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82946569893) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16adad0b0076adab0b5476ad6d085a03b400018000), (unpackWindows 4 3 5 0x2735341350000), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82946569893) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 1285075457
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff703c00c0cf0f3c0c01
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003b00e333cf32fff4332cccbf32
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 1288275457
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff7cc1c304cc103f4c01c0f000133c0030c0c0c30f3c00c1
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333cf0e0c3b30efc3800e3ccbf320ccbffd00cb032cccb00e
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 1291475457
noncomputable def c2360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01c0f0c3c3004cf000c303030c3cf0
noncomputable def c2360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdc304cc1f3070fd
noncomputable def c2360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2360tll c2360tlr
noncomputable def c2360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e03cb0f20038f32c0c8332cccbf32
noncomputable def c2360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333cf0ef03830ecc3bf0e
noncomputable def c2360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2360trl c2360trr
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tll_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tll.values = true := by
  decide +kernel
theorem c2360tlr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tlr.values = true := by
  decide +kernel
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2360tll c2360tlr (by decide +kernel) c2360tll_closed c2360tlr_closed
theorem c2360trl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360trl.values = true := by
  decide +kernel
theorem c2360trr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360trr.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2360trl c2360trr (by decide +kernel) c2360trl_closed c2360trr_closed
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 1301075457
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33301cc0073c01330f03cf0300f0c33c30cc0cc300f0c03030000c0c030030c030f0
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0f03c30cf30c38cc0e00c38300f00cc800fd00ff43cc10c30730c1cf304c00e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 1304275457
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03c30cc030f00f3c0cc30000c0c0300c0c03c30
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc043c01cf007300130cf000010c0040c01
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52284) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc803fd000cb3cc10c30730c10f30400fd
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33cc30e30038cc0e00c38300f
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52284) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 1307475457
noncomputable def c2363tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30330c3cc300f0c03030000c0c030f00c0f030
noncomputable def c2363tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f00fcc0ff30303c0cf30f0cc033303ccc3cf30
noncomputable def c2363tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49968) c2363tlll c2363tllr
noncomputable def c2363tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3c33fc3cff0300f0c3f0333c3ccf00f3c3c3f0
noncomputable def c2363tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c307330133cf33001cf0073f01
noncomputable def c2363tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c2363tlrl c2363tlrr
noncomputable def c2363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c2363tll c2363tlr
noncomputable def c2363trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc13cf043fc1cff0433c10f3073cc13f30733c1
noncomputable def c2363trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320c0c80c320f0c803fd0c3f40cfd0f3f40032
noncomputable def c2363trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2363trll c2363trlr
noncomputable def c2363trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f03c38cf0e0fc38c30e03038cc0e00c38330e
noncomputable def c2363trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff0f0c33cf30f0f03cfc0f0cc3c3f0f
noncomputable def c2363trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2363trrl c2363trrr
noncomputable def c2363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2363trl c2363trr
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2363t⟩
theorem c2363tlll_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tlll.values = true := by
  decide +kernel
theorem c2363tllr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tllr.values = true := by
  decide +kernel
theorem c2363tll_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49968) c2363tlll c2363tllr (by decide +kernel) c2363tlll_closed c2363tllr_closed
theorem c2363tlrl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tlrl.values = true := by
  decide +kernel
theorem c2363tlrr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tlrr.values = true := by
  decide +kernel
theorem c2363tlr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c2363tlrl c2363tlrr (by decide +kernel) c2363tlrl_closed c2363tlrr_closed
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c2363tll c2363tlr (by decide +kernel) c2363tll_closed c2363tlr_closed
theorem c2363trll_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trll.values = true := by
  decide +kernel
theorem c2363trlr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trlr.values = true := by
  decide +kernel
theorem c2363trl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2363trll c2363trlr (by decide +kernel) c2363trll_closed c2363trlr_closed
theorem c2363trrl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trrl.values = true := by
  decide +kernel
theorem c2363trrr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trrr.values = true := by
  decide +kernel
theorem c2363trr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2363trrl c2363trrr (by decide +kernel) c2363trrl_closed c2363trrr_closed
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2363trl c2363trr (by decide +kernel) c2363trl_closed c2363trr_closed
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 1317075457
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdf3070c133040fd3007cf0c0f0c3000c303033c00c1
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcfb33e3cf8c0fc0fbf3200fb332fff43323cc833e
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 1320275457
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff703c00c0cf0f3c0c01
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00fb03e333cf32fff4332cccbf32
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 1323475457
noncomputable def c2366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01c0f3c3c3004cf000c3030f0c3cf0
noncomputable def c2366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc304cc1f307cfd
noncomputable def c2366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2366tll c2366tlr
noncomputable def c2366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33cbcf200f8f32f0c8332cccbf32
noncomputable def c2366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cf3ef0f833eccfbf3e
noncomputable def c2366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2366trl c2366trr
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366tll_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tll.values = true := by
  decide +kernel
theorem c2366tlr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tlr.values = true := by
  decide +kernel
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2366tll c2366tlr (by decide +kernel) c2366tll_closed c2366tlr_closed
theorem c2366trl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366trl.values = true := by
  decide +kernel
theorem c2366trr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366trr.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2366trl c2366trr (by decide +kernel) c2366trl_closed c2366trr_closed
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 1333075457
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00ff40332300fb3001000c030f0300f000c1
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 1336275457
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cc00400c10c304c03c000c030f00f3c0c33c
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf00cf8c33e0c33c03320f3073cc100ff4c03e
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 1339475457
noncomputable def c2369tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x65b70000f3de0000740d5d94c0001de4cd65700561000119340000000000c00054a0000090c0001c00033c4196dc00000f40
noncomputable def c2369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d96c000f79c401d93de4db3500764040d6d7558590000101165b70f3cf3de1528900000401000000003100400000033d51d
noncomputable def c2369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447346629660536) c2369tll c2369tlr
noncomputable def c2369trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x103574d58054a00010d2600054010d84a800004cd5c7021d96cf3cf79c400000031070200000d5d31c0800007933571e
noncomputable def c2369trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d96cf3de713c00150000ca3f1d96c03de713c0015010357860001cf793359801d900f7936e00764f3de4db8765b00041c37
noncomputable def c2369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5914170232166) c2369trl c2369trr
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130133230083697) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xf3de00f7903573de4c00103cf3c03cf0003de4cd0103400040000c0000), (unpackWindows 7 3 6 0x5611d96c01d900054054a0001c0000), c2369t⟩
theorem c2369tll_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tll.values = true := by
  decide +kernel
theorem c2369tlr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tlr.values = true := by
  decide +kernel
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447346629660536) c2369tll c2369tlr (by decide +kernel) c2369tll_closed c2369tlr_closed
theorem c2369trl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369trl.values = true := by
  decide +kernel
theorem c2369trr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369trr.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5914170232166) c2369trl c2369trr (by decide +kernel) c2369trl_closed c2369trr_closed
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130133230083697) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 1288275477
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f4cc1f307cfd0307cf0c0f3c3000c303033c30c1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ecc38f0ef03cf32fcc8332fff4c32ccc830e
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 1310675477
noncomputable def c2371tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000de41498800048c8a62000123135500001800000000060149380001808a4e0000600155000048c
noncomputable def c2371tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5263ace9392298807a4e4ad55ace9392b55007a4e44c5801eb322aa66b3acd84c59aceb361498807a4e4
noncomputable def c2371tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2930778811592) c2371tlll c2371tllr
noncomputable def c2371tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1bea76aa48003a9d4c52000ea76b5ee7597e8057a3d65fa2b5e8f597e8057b9d65fa00000003201
noncomputable def c2371tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x52639d674c41556759d31ad559d674c54988f59d318a6a000f4a41550f59d31ad543d674c62988f59d31
noncomputable def c2371tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415862828329) c2371tlrl c2371tlrr
noncomputable def c2371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377511052516) c2371tll c2371tlr
noncomputable def c2371trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56bacebaa80000064382002bacebaaaaa48000382002bacbebd415aeb2faf5ad6bacbebd53148000382
noncomputable def c2371trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c523d663a931480038eaaa923d663a9314807a956aa93acead19314eb3ab46aa9201ea55aaa480038ea
noncomputable def c2371trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979343347370) c2371trll c2371trlr
noncomputable def c2371trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad6b9d654feb5a8f5953f056b9d654fc00a800353f52639d5989e298e756627056a3d654fc155675662752623d4989e2988f5262705543d4989d314e7598ea526a000143e29a800050fad543d4989eb556756627
noncomputable def c2371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2930484025578) c2371trl c2371trr
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377506987313) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x359d007aceb23d640018000), (unpackWindows 12 3 5 0xad6a0ad629aa935002b14c5498d6aa055498a6aa48000), c2371t⟩
theorem c2371tlll_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tlll.values = true := by
  decide +kernel
theorem c2371tllr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tllr.values = true := by
  decide +kernel
theorem c2371tll_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2930778811592) c2371tlll c2371tllr (by decide +kernel) c2371tlll_closed c2371tllr_closed
theorem c2371tlrl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tlrl.values = true := by
  decide +kernel
theorem c2371tlrr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tlrr.values = true := by
  decide +kernel
theorem c2371tlr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415862828329) c2371tlrl c2371tlrr (by decide +kernel) c2371tlrl_closed c2371tlrr_closed
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377511052516) c2371tll c2371tlr (by decide +kernel) c2371tll_closed c2371tlr_closed
theorem c2371trll_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371trll.values = true := by
  decide +kernel
theorem c2371trlr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371trlr.values = true := by
  decide +kernel
theorem c2371trl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979343347370) c2371trll c2371trlr (by decide +kernel) c2371trll_closed c2371trlr_closed
theorem c2371trr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371trr.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2930484025578) c2371trl c2371trr (by decide +kernel) c2371trl_closed c2371trr_closed
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377506987313) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 1320275477
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f4cc1f307cfd0307cf0c0f3c3000c303033c30c1
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3eccf8f3ef03cf32fcc8332fff4c32ccc833e
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 1342675477
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf3c33c3c0f0033cc0cf030f0cc3c0f030000c3c030fc0c0c03c
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fdf0ff7f0fd00ff703fd0c3f730fdc0304f0c1fc304f0fd
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33efccfb30f20ccfb333e30ccbc332fc0c80332c0cc830f2
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33fcccf0f33f3ccf0333f0ccffc03c30cfcc33ccccf
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 1537875497
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc00cc03333ff320ccb3323cc8003
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 1665875497
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff403c00c0cf0f3c303c
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cf32fff4332cccbf32
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 1729875497
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc30403dc0f703c00c0cf0f3c00c1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffcc8c03333f3323ff7ffd0cc8f32
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 1857875497
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003f00f333ff320ccb3323cc8c03
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 2177875497
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ff320ccb3323cc8c33
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 2497875497
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70c10ff73fd00f303c00c0cf0f3c00c1
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ff320ccb3323cc8c33
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 1281875537
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0ff4332c0f003033c00c1
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 1304275557
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fccff303ccfc0ff0ccf0f30c3c0c3000c3030ccc0cf0
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0c38c0f3c3c3fd00c8fc10304cc103f4332
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 1294675577
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff70c10ff73fdc0f3c3c00c0cf0f3c00c1
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fccec03cccf33cbcf2ccc8f32fcc8cce
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 1310675577
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fcfff3c3cc3f3cfc0fc0ff000c00f033c303c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cfce0c3cccf33c8ff20f043fd0cc8cce
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 1345875597
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c332330c0c100c0cf0c0f03fd
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 1537875597
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff30f00f333ff320ccb3323cc8cc3
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 1665875597
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccf0ff4332030c33cccf0cf000c0330c0f00c1
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 1729875597
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4332330c0c100c0cf0c0f033d
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 1857875597
noncomputable def c2388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff303cc3f03f000c00f033c0ff0
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333ccc30f043fd0cc8fc3
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 1985875597
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff433233cfc3c00c0cf0c0f00c1
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 2305875597
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff0ff000c0cf00fc303c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf30f043fd0cc83f3
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 2369875597
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33233cc0c100c0cf0c0f03fd
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 2497875597
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff303c00c0cf03fc00fc
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3f30ff433233ccff3
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 2629075217
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c3030f0c0cf0
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4fc1ff0703df3043c103070c133073c1
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb3323ff7ffdf3f43fdcff4c32
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf300cc0fcc38f0efc3bc0f
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 2632275217
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffdf30703d0ff40c1c304cf000c3030f3c0cc1
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0efc38c03fcc830e0ccb3323ccb30e
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 2645075217
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32019dfe000df0013f807a7e0bcfe01e9f8000b8f54eb0000000006018b40000180000e000de4277b8f54eb0
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbcefaa767740006a9d9dd04efaa76774136007ac51bdd80001634000006fb9dbb16000f486f36007ac51
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100394861965) c2395tll c2395tlr
noncomputable def c2395trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f3b8070fb205d801ea8baf76007aa2e04ee01c3eca7798f4fbfd04ee01beff6f3b806fbfd00263d3eff40000064382
noncomputable def c2395trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9de63d519def3b807a63f00263d519de77b800363f9de63d63ecaec58000403002e000d8fc13b807a63f
noncomputable def c2395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566229938) c2395trl c2395trr
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2711734990953) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d500018000), (unpackWindows 10 3 5 0x277bde7704ee005e7798013bdd80bb2ec58000), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100394861965) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395trl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395trl.values = true := by
  decide +kernel
theorem c2395trr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395trr.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566229938) c2395trl c2395trr (by decide +kernel) c2395trl_closed c2395trr_closed
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2711734990953) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
