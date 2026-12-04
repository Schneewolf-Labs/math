import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4447M : Machine 4 := unpackMachine4 23958244477
noncomputable def c4447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc80f2c3c8f0c03c4c0c00c03300c33032
noncomputable def c4447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0fccff30f38fce33cfc3f
noncomputable def c4447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4447tl c4447tr
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4447t⟩
theorem c4447tl_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tl.values = true := by
  decide +kernel
theorem c4447tr_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tr.values = true := by
  decide +kernel
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4447tl c4447tr (by decide +kernel) c4447tl_closed c4447tr_closed
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 1030244477
noncomputable def c4448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc00033000c0c030c3f0000c003f0c0fc3c3f0
noncomputable def c4448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7f3cc003c733cc30f33c3cc0cf30f3cc
noncomputable def c4448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c4448tll c4448tlr
noncomputable def c4448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8fff1fffc43ff1c3fc4cff1f3fc73ff1
noncomputable def c4448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf00f30c3cfc0ce0033b00ce3033800f3
noncomputable def c4448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4448trl c4448trr
noncomputable def c4448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4448tl c4448tr
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4448t⟩
theorem c4448tll_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tll.values = true := by
  decide +kernel
theorem c4448tlr_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tlr.values = true := by
  decide +kernel
theorem c4448tl_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c4448tll c4448tlr (by decide +kernel) c4448tll_closed c4448tlr_closed
theorem c4448trl_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448trl.values = true := by
  decide +kernel
theorem c4448trr_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448trr.values = true := by
  decide +kernel
theorem c4448tr_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4448trl c4448trr (by decide +kernel) c4448trl_closed c4448trr_closed
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4448tl c4448tr (by decide +kernel) c4448tl_closed c4448tr_closed
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 1033508477
noncomputable def c4449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f33033800f3300cb000d000c800ce03fc433cc003c4300c000c003f000f30000d
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4449t⟩
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 2) c4449t.values = true := by
  decide +kernel
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 1033516477
noncomputable def c4450tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x500e5b6a800005db64950c00000000ef81400000db64f81400000db649180000050000050c00000000001802ab9500000180cab9500000180aab950000050c
noncomputable def c4450tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x155c002db6c001559002db534e5559002db53400000002db6c0e439500e5b534e555900e5b6a82ab9500e5b5340439500e5b53400005002db534
noncomputable def c4450tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23472011327144) c4450tlll c4450tllr
noncomputable def c4450tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6c9232815721cdb64f8548721cdb64f8540000000003281e555cdb64f8540155c000ef854e555c000ef8540155cdb64f8540021cdb64f854
noncomputable def c4450tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x155c000039550021c1cb6dac95721c1cb6dac98721c1cb6dac9e555c00003ac9000001cb6d9150021c00000b1d5721c00000b1d0155c1cb6dac9
noncomputable def c4450tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 95867521) c4450tlrl c4450tlrr
noncomputable def c4450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4034503302297280) c4450tll c4450tlr
noncomputable def c4450trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xaa00000382000aa05b6dcf1572aa05b6dcf1872aa05b6dcf1572aa1cb6d9650155c00000ad95655c00000ad9000aa1cb6d965872aa1cb6d965
noncomputable def c4450trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xe439096db2e3e2ab9096db2e3eaab9096db2e3e0439096db2e3eaab9000007e3e000aa96db2e260001000007e3e2ab9000007e3e0001096db2e3e
noncomputable def c4450trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1533449353560962) c4450trll c4450trlr
noncomputable def c4450trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x596db27ab00005000077ab2ab95000077abaab95000077abaab2a00016e6e872aa00072e6e000aa00016e6e2ab2a00016e6e0000096db2483
noncomputable def c4450trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xaab9000016df3aab2a00072df30001000016df32ab9000016df3000aa00072df3aab9596db27ab0439596db27abe439596db27ab2ab2a00072df3
noncomputable def c4450trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 751608922843051) c4450trrl c4450trrr
noncomputable def c4450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1533449354030702) c4450trl c4450trr
noncomputable def c4450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1518820694964565) c4450tl c4450tr
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x2db00e5b0001696db2000721cb6ddb649000070000300000), (unpackWindows 24 4 5 0x8721c5721c0021c5655ce555c0155ce555901559e439504395aab952ab95e439004390aab902ab9000010aab2a2ab2a872aa572aa000aa0000500000), c4450t⟩
theorem c4450tlll_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlll.values = true := by
  decide +kernel
theorem c4450tllr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tllr.values = true := by
  decide +kernel
theorem c4450tll_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23472011327144) c4450tlll c4450tllr (by decide +kernel) c4450tlll_closed c4450tllr_closed
theorem c4450tlrl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlrl.values = true := by
  decide +kernel
theorem c4450tlrr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlrr.values = true := by
  decide +kernel
theorem c4450tlr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 95867521) c4450tlrl c4450tlrr (by decide +kernel) c4450tlrl_closed c4450tlrr_closed
theorem c4450tl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4034503302297280) c4450tll c4450tlr (by decide +kernel) c4450tll_closed c4450tlr_closed
theorem c4450trll_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trll.values = true := by
  decide +kernel
theorem c4450trlr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trlr.values = true := by
  decide +kernel
theorem c4450trl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1533449353560962) c4450trll c4450trlr (by decide +kernel) c4450trll_closed c4450trlr_closed
theorem c4450trrl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trrl.values = true := by
  decide +kernel
theorem c4450trrr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trrr.values = true := by
  decide +kernel
theorem c4450trr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 751608922843051) c4450trrl c4450trrr (by decide +kernel) c4450trrl_closed c4450trrr_closed
theorem c4450tr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1533449354030702) c4450trl c4450trr (by decide +kernel) c4450trl_closed c4450trr_closed
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1518820694964565) c4450tl c4450tr (by decide +kernel) c4450tl_closed c4450tr_closed
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 1033588477
noncomputable def c4451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c03033cc
noncomputable def c4451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff703fd03ff700fd000f7003d003f403fd
noncomputable def c4451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4451tll c4451tlr
noncomputable def c4451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30338cff200338c3f2003c8c0f200fc80ff2
noncomputable def c4451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc30f330f380fce33f3803f3
noncomputable def c4451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c4451trl c4451trr
noncomputable def c4451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4451tl c4451tr
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4451t⟩
theorem c4451tll_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tll.values = true := by
  decide +kernel
theorem c4451tlr_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tlr.values = true := by
  decide +kernel
theorem c4451tl_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4451tll c4451tlr (by decide +kernel) c4451tll_closed c4451tlr_closed
theorem c4451trl_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451trl.values = true := by
  decide +kernel
theorem c4451trr_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451trr.values = true := by
  decide +kernel
theorem c4451tr_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c4451trl c4451trr (by decide +kernel) c4451trl_closed c4451trr_closed
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4451tl c4451tr (by decide +kernel) c4451tl_closed c4451tr_closed
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 1033596477
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f700fd03fc43fcc003c4003d00f303ff00c03033f0000c003f003fc033cc
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fcc30f3003ccc0f330fccc0ce30f38c03203ff70ffd00338cfce
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 1036644477
noncomputable def c4453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc0c03003ccc0f30c3f0000c003f0c0fc3c3f0
noncomputable def c4453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7f3cc0cf3333cc3cf3000f1
noncomputable def c4453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c4453tll c4453tlr
noncomputable def c4453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x380032300c8fff1f3fc43ff1cffc7fff1
noncomputable def c4453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf00f30c3cfc0ce0033b00ce3033800f3
noncomputable def c4453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c4453trl c4453trr
noncomputable def c4453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c4453tl c4453tr
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4453t⟩
theorem c4453tll_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tll.values = true := by
  decide +kernel
theorem c4453tlr_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tlr.values = true := by
  decide +kernel
theorem c4453tl_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c4453tll c4453tlr (by decide +kernel) c4453tll_closed c4453tlr_closed
theorem c4453trl_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453trl.values = true := by
  decide +kernel
theorem c4453trr_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453trr.values = true := by
  decide +kernel
theorem c4453tr_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c4453trl c4453trr (by decide +kernel) c4453trl_closed c4453trr_closed
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c4453tl c4453tr (by decide +kernel) c4453tl_closed c4453tr_closed
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 2319844477
noncomputable def c4454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce33cc0f100c0c0c0f33032
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4454t⟩
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  decide +kernel
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 4879844477
noncomputable def c4455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc0c03003ccc0f30c3f0000c003f0c0fc3c3f0
noncomputable def c4455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7f3cc0cf3333cc3cf3000f1
noncomputable def c4455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c4455tll c4455tlr
noncomputable def c4455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3380032300c8fff1f3fc43ff1cffc7fff1
noncomputable def c4455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003f30f30003f00f33033bc0ce003cc30f3
noncomputable def c4455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c4455trl c4455trr
noncomputable def c4455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c4455tl c4455tr
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4455t⟩
theorem c4455tll_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tll.values = true := by
  decide +kernel
theorem c4455tlr_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tlr.values = true := by
  decide +kernel
theorem c4455tl_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c4455tll c4455tlr (by decide +kernel) c4455tll_closed c4455tlr_closed
theorem c4455trl_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455trl.values = true := by
  decide +kernel
theorem c4455trr_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455trr.values = true := by
  decide +kernel
theorem c4455tr_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c4455trl c4455trr (by decide +kernel) c4455trl_closed c4455trr_closed
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c4455tl c4455tr (by decide +kernel) c4455tl_closed c4455tr_closed
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 6159844477
noncomputable def c4456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf3330f000c00f030303cc
noncomputable def c4456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3003f0ce00cccf3c0cb00ecfc4ff1ffc40ce
noncomputable def c4456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4456tl c4456tr
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4456t⟩
theorem c4456tl_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tl.values = true := by
  decide +kernel
theorem c4456tr_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tr.values = true := by
  decide +kernel
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4456tl c4456tr (by decide +kernel) c4456tl_closed c4456tr_closed
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 8719844477
noncomputable def c4457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce33cc0f100c0c0c0f33032
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4457t⟩
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  decide +kernel
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 11279844477
noncomputable def c4458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f0c3cc000f30338c0320033800f303fc433cc003c4300c000c003f000f300032
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4458t⟩
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 2) c4458t.values = true := by
  decide +kernel
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 12559844477
noncomputable def c4459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4f0ccfc33003ccf03c0300c000c000f0303c030cc
noncomputable def c4459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0033c00cc30f33003bc00e3cfc7f3f1300c800ce
noncomputable def c4459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c4459tl c4459tr
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c4459t⟩
theorem c4459tl_closed : every (GhostNGram.checkLocal c4459M c4459S 2) c4459tl.values = true := by
  decide +kernel
theorem c4459tr_closed : every (GhostNGram.checkLocal c4459M c4459S 2) c4459tr.values = true := by
  decide +kernel
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 2) c4459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c4459tl c4459tr (by decide +kernel) c4459tl_closed c4459tr_closed
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 18959844477
noncomputable def c4460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f303cccf33fcc33300ccc3330f000c00f03033ccc
noncomputable def c4460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf300fcc33c33803333cc00ec03bff1cfc4ff1c0c80ce
noncomputable def c4460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4460tl c4460tr
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4460t⟩
theorem c4460tl_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tl.values = true := by
  decide +kernel
theorem c4460tr_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tr.values = true := by
  decide +kernel
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4460tl c4460tr (by decide +kernel) c4460tl_closed c4460tr_closed
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 21519844477
noncomputable def c4461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf3330f000c00f030303cc
noncomputable def c4461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf300ff0ce00cccf3c0cb00ecfc4ff1ffc40ce
noncomputable def c4461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4461tl c4461tr
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4461t⟩
theorem c4461tl_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tl.values = true := by
  decide +kernel
theorem c4461tr_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tr.values = true := by
  decide +kernel
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4461tl c4461tr (by decide +kernel) c4461tl_closed c4461tr_closed
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 22799844477
noncomputable def c4462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce33cc0f100c0c0c0f33032
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4462t⟩
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  decide +kernel
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 24079844477
noncomputable def c4463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c03033cc
noncomputable def c4463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3380ff233fc803f2300c800f2303c8c3f2
noncomputable def c4463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4463tll c4463tlr
noncomputable def c4463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f30cfcccfce00f38c3ce03f3830f3
noncomputable def c4463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03fff00ff000ff003f003fc03ff
noncomputable def c4463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c4463trl c4463trr
noncomputable def c4463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c4463tl c4463tr
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4463t⟩
theorem c4463tll_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tll.values = true := by
  decide +kernel
theorem c4463tlr_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tlr.values = true := by
  decide +kernel
theorem c4463tl_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4463tll c4463tlr (by decide +kernel) c4463tll_closed c4463tlr_closed
theorem c4463trl_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463trl.values = true := by
  decide +kernel
theorem c4463trr_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463trr.values = true := by
  decide +kernel
theorem c4463tr_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c4463trl c4463trr (by decide +kernel) c4463trl_closed c4463trr_closed
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c4463tl c4463tr (by decide +kernel) c4463tl_closed c4463tr_closed
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 1046244477
noncomputable def c4464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3033b0f2cfc83cec0c83cc03c4c0c00c03303c33332
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4464t⟩
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  decide +kernel
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 1049508477
noncomputable def c4465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c4465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc4fcc3c30ccc0f30031
noncomputable def c4465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c4465tll c4465tlr
noncomputable def c4465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f20ccb332c3c8fcd0334ccd0f37032
noncomputable def c4465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf380f333cf0ce0c3b30e03383ce
noncomputable def c4465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4465trl c4465trr
noncomputable def c4465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4465tl c4465tr
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4465t⟩
theorem c4465tll_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tll.values = true := by
  decide +kernel
theorem c4465tlr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tlr.values = true := by
  decide +kernel
theorem c4465tl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c4465tll c4465tlr (by decide +kernel) c4465tll_closed c4465tlr_closed
theorem c4465trl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465trl.values = true := by
  decide +kernel
theorem c4465trr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465trr.values = true := by
  decide +kernel
theorem c4465tr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4465trl c4465trr (by decide +kernel) c4465trl_closed c4465trr_closed
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4465tl c4465tr (by decide +kernel) c4465tl_closed c4465tr_closed
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 1049588477
noncomputable def c4466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4f313f30ccc0f30c31ffc03f03fc0cf000c3c30f3c0c0c
noncomputable def c4466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc3ce033b0cecf3b0320fc83fd0fc4cfd3ff700e
noncomputable def c4466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4466tl c4466tr
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4466t⟩
theorem c4466tl_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466tl.values = true := by
  decide +kernel
theorem c4466tr_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466tr.values = true := by
  decide +kernel
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4466tl c4466tr (by decide +kernel) c4466tl_closed c4466tr_closed
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 2332644477
noncomputable def c4467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc8c320cc803203c43f1c0c83cc3c30ccc30300300fc000c0c30fcc
noncomputable def c4467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fccff303cc3cecf38cf3033b00ecc383f203cb0f2cfcb0ce
noncomputable def c4467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4467tl c4467tr
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4467t⟩
theorem c4467tl_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tl.values = true := by
  decide +kernel
theorem c4467tr_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tr.values = true := by
  decide +kernel
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4467tl c4467tr (by decide +kernel) c4467tl_closed c4467tr_closed
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 4892644477
noncomputable def c4468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332c0c83f100c8c323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf03cc3cecf38cf3033830ecc3800ec3cb3f2c03b0ce
noncomputable def c4468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4468tl c4468tr
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4468t⟩
theorem c4468tl_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468tl.values = true := by
  decide +kernel
theorem c4468tr_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468tr.values = true := by
  decide +kernel
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4468tl c4468tr (by decide +kernel) c4468tl_closed c4468tr_closed
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 6172644477
noncomputable def c4469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cb3323cc8c320fc70320cc8fcc33303cc303003003c03f03c300f1
noncomputable def c4469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0fcc0f333ccff300cc3cecf380cec03b30ec338333
noncomputable def c4469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4469tl c4469tr
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4469t⟩
theorem c4469tl_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469tl.values = true := by
  decide +kernel
theorem c4469tr_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469tr.values = true := by
  decide +kernel
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4469tl c4469tr (by decide +kernel) c4469tl_closed c4469tr_closed
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 8732644477
noncomputable def c4470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc320cc83f13f300f1c0c8f0c33303f000c033030303cc
noncomputable def c4470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3033c0f30f3b3ce33cf30e033b3f23ccb0f2c03b0ce
noncomputable def c4470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4470tl c4470tr
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4470t⟩
theorem c4470tl_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470tl.values = true := by
  decide +kernel
theorem c4470tr_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470tr.values = true := by
  decide +kernel
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4470tl c4470tr (by decide +kernel) c4470tl_closed c4470tr_closed
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 11292644477
noncomputable def c4471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0cfcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4471tl c4471tr
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4471t⟩
theorem c4471tl_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471tl.values = true := by
  decide +kernel
theorem c4471tr_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471tr.values = true := by
  decide +kernel
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4471tl c4471tr (by decide +kernel) c4471tl_closed c4471tr_closed
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 12572644477
noncomputable def c4472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332c0c80f10fc4c320f30f0c33303f000c00f03030fcc
noncomputable def c4472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3033c0f3cf3833333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4472tl c4472tr
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4472t⟩
theorem c4472tl_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tl.values = true := by
  decide +kernel
theorem c4472tr_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tr.values = true := by
  decide +kernel
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4472tl c4472tr (by decide +kernel) c4472tl_closed c4472tr_closed
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 15132644477
noncomputable def c4473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4473tl c4473tr
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4473t⟩
theorem c4473tl_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tl.values = true := by
  decide +kernel
theorem c4473tr_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tr.values = true := by
  decide +kernel
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4473tl c4473tr (by decide +kernel) c4473tl_closed c4473tr_closed
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 17692644477
noncomputable def c4474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb332c0c83f100c8c323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff03cc3cecf38cf3033b30e3c3b00ecfc800e303b0ce
noncomputable def c4474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4474tl c4474tr
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4474t⟩
theorem c4474tl_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474tl.values = true := by
  decide +kernel
theorem c4474tr_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474tr.values = true := by
  decide +kernel
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4474tl c4474tr (by decide +kernel) c4474tl_closed c4474tr_closed
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 18972644477
noncomputable def c4475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc8f32c3c8332c0c8c32ccc80f10f30fcc3c300300fc0c0c33303f1
noncomputable def c4475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3fcccf3f3cfff3fccf3cef0cf0cecc380ce0f380f3
noncomputable def c4475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4475tl c4475tr
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4475t⟩
theorem c4475tl_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475tl.values = true := by
  decide +kernel
theorem c4475tr_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475tr.values = true := by
  decide +kernel
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4475tl c4475tr (by decide +kernel) c4475tl_closed c4475tr_closed
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 21532644477
noncomputable def c4476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4476tl c4476tr
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4476t⟩
theorem c4476tl_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tl.values = true := by
  decide +kernel
theorem c4476tr_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tr.values = true := by
  decide +kernel
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4476tl c4476tr (by decide +kernel) c4476tl_closed c4476tr_closed
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 22812644477
noncomputable def c4477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4477tl c4477tr
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4477t⟩
theorem c4477tl_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477tl.values = true := by
  decide +kernel
theorem c4477tr_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477tr.values = true := by
  decide +kernel
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4477tl c4477tr (by decide +kernel) c4477tl_closed c4477tr_closed
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 24092644477
noncomputable def c4478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3230c83f1c0c83323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fccf3cf380f30fcc0cec33b00e0fcb3f2cc383ce
noncomputable def c4478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4478tl c4478tr
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4478t⟩
theorem c4478tl_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tl.values = true := by
  decide +kernel
theorem c4478tr_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tr.values = true := by
  decide +kernel
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4478tl c4478tr (by decide +kernel) c4478tl_closed c4478tr_closed
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
noncomputable def c4479M : Machine 4 := unpackMachine4 25372644477
noncomputable def c4479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fccf3cf380f30fcc0cec33b00ec3cb3f2cc383ce
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4479t⟩
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tl.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tr.values = true := by
  decide +kernel
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 1055844477
noncomputable def c4480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cb3f2c0c80f10fc73320f300cc3330c0c00c00f03c30fcc
noncomputable def c4480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc33300ccc333ccf0ce0f3b30ec03830e033b3ce
noncomputable def c4480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4480tl c4480tr
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4480t⟩
theorem c4480tl_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tl.values = true := by
  decide +kernel
theorem c4480tr_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tr.values = true := by
  decide +kernel
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4480tl c4480tr (by decide +kernel) c4480tl_closed c4480tr_closed
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 1062244477
noncomputable def c4481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c80fe0f3003030300f1
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4481t⟩
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481t.values = true := by
  decide +kernel
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 1065508477
noncomputable def c4482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f1ff30c31c3c43cccf30c0c00c3c30f030fcc
noncomputable def c4482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0fe3cfbf3ec3fb03e0cfb0323337ccd00fb33e
noncomputable def c4482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4482tl c4482tr
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4482t⟩
theorem c4482tl_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482tl.values = true := by
  decide +kernel
theorem c4482tr_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482tr.values = true := by
  decide +kernel
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4482tl c4482tr (by decide +kernel) c4482tl_closed c4482tr_closed
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 1065588477
noncomputable def c4483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03203f80f100c0c0c0f30c3d
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4483t⟩
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 1) c4483t.values = true := by
  decide +kernel
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 4908644477
noncomputable def c4484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb0f1c0cb3cc00c0c0c0f300f1
noncomputable def c4484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33c0fe00fb03e30f8cf3
noncomputable def c4484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4484tl c4484tr
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4484t⟩
theorem c4484tl_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484tl.values = true := by
  decide +kernel
theorem c4484tr_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484tr.values = true := by
  decide +kernel
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4484tl c4484tr (by decide +kernel) c4484tl_closed c4484tr_closed
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 6188644477
noncomputable def c4485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1ff300f10fc73ccf3303cc303003003c30f03330fcc
noncomputable def c4485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc03fcf3003c0cf00cc0fec3fb03e30cbc3230f8cf3
noncomputable def c4485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4485tl c4485tr
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4485t⟩
theorem c4485tl_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485tl.values = true := by
  decide +kernel
theorem c4485tr_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485tr.values = true := by
  decide +kernel
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4485tl c4485tr (by decide +kernel) c4485tl_closed c4485tr_closed
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 8748644477
noncomputable def c4486tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a247cb657112b80f494494ae03d25100541f2d95c000a7cb50b00001f2d5b800000000600002800040c000003b5c50a8b80f4944
noncomputable def c4486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2578800089ebc620000e09d78800038245e2000227800065ab28194a47cb657000700f495c0000000ca040540000382
noncomputable def c4486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1179269650780) c4486tll c4486tlr
noncomputable def c4486trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b80078e603a4001f3491790007cd295e4001f34912900f9bb6001c001eed805400f9bb62a2403e6eda52900f9bb6
noncomputable def c4486trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x252b80f96cb001c03e5b2ca8b80f96cb44ae03e5b2e5788007a4794ae001e39800280076a345e2001e91c0eb8007a47
noncomputable def c4486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1179908077798) c4486trl c4486trr
noncomputable def c4486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63216552094) c4486tl c4486tr
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cb40038000), (unpackWindows 13 3 5 0x4a5744ae075ca8bca5244a4544a578a2f1001c02a00028000), c4486t⟩
theorem c4486tll_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tll.values = true := by
  decide +kernel
theorem c4486tlr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tlr.values = true := by
  decide +kernel
theorem c4486tl_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1179269650780) c4486tll c4486tlr (by decide +kernel) c4486tll_closed c4486tlr_closed
theorem c4486trl_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486trl.values = true := by
  decide +kernel
theorem c4486trr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486trr.values = true := by
  decide +kernel
theorem c4486tr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1179908077798) c4486trl c4486trr (by decide +kernel) c4486trl_closed c4486trr_closed
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63216552094) c4486tl c4486tr (by decide +kernel) c4486tl_closed c4486tr_closed
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 11308644477
noncomputable def c4487tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352328101540000e0800000ef8140000000ca040001d23281000a0001430002c8e950c0000000060000048e9180000186a4600002e1a950c
noncomputable def c4487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fb86c256ebdc37b28aad9fb8ab62ab7dee2ad80080007dbe0154d91f698055770dda6000186c8e0810d8000a9e2ab786caa78002f7b86aa
noncomputable def c4487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317805945730) c4487tll c4487tlr
noncomputable def c4487trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5537b8bee0155dee2fb95baf7bdee22aafdef7b8800800f8bee2aae7ef7b895bab7bdee256ea03f7b88aabe1bdee256ea7ef7b88aabb7bdee2
noncomputable def c4487trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155def717caadf7bdc57002003f717c05537bdc5f0436001f15caade1bdc570001dc3520c000770d917000a001deacaad9fbdc57
noncomputable def c4487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56915075) c4487trl c4487trr
noncomputable def c4487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71806516962) c4487tl c4487tr
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3bdeb7bd3f7b86f407ef7b83f7186cbb86e1a991d2d91c0038000), (unpackWindows 6 3 5 0x10d955b002002a80028000), c4487t⟩
theorem c4487tll_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tll.values = true := by
  decide +kernel
theorem c4487tlr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tlr.values = true := by
  decide +kernel
theorem c4487tl_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317805945730) c4487tll c4487tlr (by decide +kernel) c4487tll_closed c4487tlr_closed
theorem c4487trl_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487trl.values = true := by
  decide +kernel
theorem c4487trr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487trr.values = true := by
  decide +kernel
theorem c4487tr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56915075) c4487trl c4487trr (by decide +kernel) c4487trl_closed c4487trr_closed
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71806516962) c4487tl c4487tr (by decide +kernel) c4487tl_closed c4487tr_closed
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 12588644477
noncomputable def c4488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0c8f032330c8c032003c403f1cc0c83ccc0c3300ccc0c0300030003c00cf00f03003cc
noncomputable def c4488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f20cfcb33f2cf3c8f0f20f3c8fcf20c3cb3f323fcc8f33230ccb333233ccb30f2
noncomputable def c4488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4488tll c4488tlr
noncomputable def c4488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc0cfe030cc3f3e03cf8cf3e003f8c33e0f0f8033e0c0fb3ff23ffc8c03e330f8333e
noncomputable def c4488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf03f3ccfcf30f3c3ccf00f3c33cf0c33c0f0f3033c3cf30fccc30f300c3ccccf
noncomputable def c4488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c4488trl c4488trr
noncomputable def c4488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c4488tl c4488tr
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4488t⟩
theorem c4488tll_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tll.values = true := by
  decide +kernel
theorem c4488tlr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tlr.values = true := by
  decide +kernel
theorem c4488tl_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4488tll c4488tlr (by decide +kernel) c4488tll_closed c4488tlr_closed
theorem c4488trl_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488trl.values = true := by
  decide +kernel
theorem c4488trr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488trr.values = true := by
  decide +kernel
theorem c4488tr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c4488trl c4488trr (by decide +kernel) c4488trl_closed c4488trr_closed
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c4488tl c4488tr (by decide +kernel) c4488tl_closed c4488tr_closed
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 15148644477
noncomputable def c4489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c0c0cf0333cc
noncomputable def c4489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fef0c8c3e03f8cf3
noncomputable def c4489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4489tl c4489tr
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4489t⟩
theorem c4489tl_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489tl.values = true := by
  decide +kernel
theorem c4489tr_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489tr.values = true := by
  decide +kernel
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4489tl c4489tr (by decide +kernel) c4489tl_closed c4489tr_closed
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 17708644477
noncomputable def c4490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c4490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fe30fbc3e03f8cf3
noncomputable def c4490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4490tl c4490tr
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4490t⟩
theorem c4490tl_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490tl.values = true := by
  decide +kernel
theorem c4490tr_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490tr.values = true := by
  decide +kernel
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4490tl c4490tr (by decide +kernel) c4490tl_closed c4490tr_closed
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 18988644477
noncomputable def c4491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0cb0f1ff300f1c0c83cccf30ccc00c0c0cf330fcc
noncomputable def c4491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fc0ffc3fccf3f3cf0fe30f80fef0ccc3f
noncomputable def c4491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4491tl c4491tr
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4491t⟩
theorem c4491tl_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tl.values = true := by
  decide +kernel
theorem c4491tr_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tr.values = true := by
  decide +kernel
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4491tl c4491tr (by decide +kernel) c4491tl_closed c4491tr_closed
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 21548644477
noncomputable def c4492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f8cf303c703200c0c0c0f33c32
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4492t⟩
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492t.values = true := by
  decide +kernel
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 24108644477
noncomputable def c4493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ec3c7032f0c8fccff303cc00c0c0ccf300f1
noncomputable def c4493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe33cfcf30ffb3fec3f8cfef3f8ffe
noncomputable def c4493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4493tl c4493tr
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4493t⟩
theorem c4493tl_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tl.values = true := by
  decide +kernel
theorem c4493tr_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tr.values = true := by
  decide +kernel
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4493tl c4493tr (by decide +kernel) c4493tl_closed c4493tr_closed
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 25388644477
noncomputable def c4494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15078c66bab5a800079e0018001e6b80c9800079e64de0000e0ab5780003829d6a0001e780004563281000118ad8500000003281000b18ad0300000000180000118ac600002800040c000003ad8500540000382
noncomputable def c4494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x64ea78c6b180c99e31ac644ea78c6b1ab5a80f1ac664ea03c6b1a75a80f1ac62a2678c6b180c980f1ac6ad6a001eb18a8980f1ac664ea001eb1805446319ae001918c66b913a8007ac69d6a001eb1913a80f1ac6
noncomputable def c4494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1642273198) c4494tll c4494tlr
noncomputable def c4494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15118c633eb5a80078bf001803c633c0c980078bf000078c56cc00046315b39d6a001e2fc00280075a39d6b18c6b1ab5ac631ac644eb18c6b1ab5a9e31ac62a2718c6b180c9c631ac664eb18c6b18002c6315a3
noncomputable def c4494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad6b18c635d93ac6318d79d6b18c635c0c9c6318d7ad6a78c635ca89c6318d744eb18c635d93a9e318d7032678c635d13a9e318d7ad6a03c635d13a80f18d764ea03c635e75a80f18d72a2678c635e75a9e318d7
noncomputable def c4494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684216015) c4494trl c4494trr
noncomputable def c4494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704384662214) c4494tl c4494tr
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x23189e3101e318ac0038000), (unpackWindows 10 3 5 0x2b5aceb564ea89d40c99513001802a00028000), c4494t⟩
theorem c4494tll_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tll.values = true := by
  decide +kernel
theorem c4494tlr_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tlr.values = true := by
  decide +kernel
theorem c4494tl_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1642273198) c4494tll c4494tlr (by decide +kernel) c4494tll_closed c4494tlr_closed
theorem c4494trl_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494trl.values = true := by
  decide +kernel
theorem c4494trr_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494trr.values = true := by
  decide +kernel
theorem c4494tr_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684216015) c4494trl c4494trr (by decide +kernel) c4494trl_closed c4494trr_closed
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704384662214) c4494tl c4494tr (by decide +kernel) c4494tl_closed c4494tr_closed
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 2351844477
noncomputable def c4495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff33c0c00c303030303cc
noncomputable def c4495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3cc0fe33c7cf1c0cb0fe
noncomputable def c4495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4495tl c4495tr
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4495t⟩
theorem c4495tl_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495tl.values = true := by
  decide +kernel
theorem c4495tr_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495tr.values = true := by
  decide +kernel
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4495tl c4495tr (by decide +kernel) c4495tl_closed c4495tr_closed
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 4911844477
noncomputable def c4496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe33cc0f100c0c0c0f33032
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4496t⟩
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  decide +kernel
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 11311844477
noncomputable def c4497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303c03e03f8c330f300f100c0c0c0333032
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4497t⟩
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  decide +kernel
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 12591844477
noncomputable def c4498tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1468ca0405500003822aa40066570055021995c0000000ca0400000ed71454a40026570002800050c00000000600000428d180000b0a35432529000995c
noncomputable def c4498tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaab8010cd3001c004297c00280076ab00000851aed52b8000cc32aa40042f9a52b8000483001c001eed80550214bb654a40002f980eb800081f
noncomputable def c4498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553626495910) c4498tl c4498tr
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21400210a340038000), (unpackWindows 7 3 5 0x129495291552001c02a80028000), c4498t⟩
theorem c4498tl_closed : every (GhostNGram.checkLocal c4498M c4498S 2) c4498tl.values = true := by
  decide +kernel
theorem c4498tr_closed : every (GhostNGram.checkLocal c4498M c4498S 2) c4498tr.values = true := by
  decide +kernel
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 2) c4498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553626495910) c4498tl c4498tr (by decide +kernel) c4498tl_closed c4498tr_closed
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 17711844477
noncomputable def c4499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f1c0cbfcccf30fcc03c4cccf3300cc00c0c0cc3303cc
noncomputable def c4499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cfcf330ff0fe30cfc3e00fb03e03fbc33
noncomputable def c4499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4499tl c4499tr
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4499t⟩
theorem c4499tl_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tl.values = true := by
  decide +kernel
theorem c4499tr_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tr.values = true := by
  decide +kernel
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4499tl c4499tr (by decide +kernel) c4499tl_closed c4499tr_closed
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 18991844477
noncomputable def c4500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cccf330cc00c0c0c0330ccc
noncomputable def c4500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc3333cc0fec0c803ec0f8c33
noncomputable def c4500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4500tl c4500tr
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4500t⟩
theorem c4500tl_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500tl.values = true := by
  decide +kernel
theorem c4500tr_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500tr.values = true := by
  decide +kernel
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4500tl c4500tr (by decide +kernel) c4500tl_closed c4500tr_closed
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 21551844477
noncomputable def c4501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf330fc03e03f8c330f300f100c0c0c0333032
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4501t⟩
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  decide +kernel
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 24111844477
noncomputable def c4502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe33cc0f100c0c0c0f33032
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4502t⟩
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  decide +kernel
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 25391844477
noncomputable def c4503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c03033cc
noncomputable def c4503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc0ffe33ff803fe300c800fe303f8c3fe
noncomputable def c4503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4503tll c4503tlr
noncomputable def c4503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc00ff303fc303f0cfcc0ff30ffcf303f
noncomputable def c4503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffccfff0ffff33ff00ffcc3ff0cffc0fff
noncomputable def c4503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c4503trl c4503trr
noncomputable def c4503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c4503tl c4503tr
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4503t⟩
theorem c4503tll_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tll.values = true := by
  decide +kernel
theorem c4503tlr_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tlr.values = true := by
  decide +kernel
theorem c4503tl_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4503tll c4503tlr (by decide +kernel) c4503tll_closed c4503tlr_closed
theorem c4503trl_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503trl.values = true := by
  decide +kernel
theorem c4503trr_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503trr.values = true := by
  decide +kernel
theorem c4503tr_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c4503trl c4503trr (by decide +kernel) c4503trl_closed c4503trr_closed
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c4503tl c4503tr (by decide +kernel) c4503tl_closed c4503tr_closed
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 1078308477
noncomputable def c4504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f10f30fcc0fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c4504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ffb3fe03cf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c4504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4504tl c4504tr
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4504t⟩
theorem c4504tl_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504tl.values = true := by
  decide +kernel
theorem c4504tr_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504tr.values = true := by
  decide +kernel
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4504tl c4504tr (by decide +kernel) c4504tl_closed c4504tr_closed
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 1078316477
noncomputable def c4505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc33303cc03c4ff03030cf000c00f00fc0f0c
noncomputable def c4505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ffb3fe0ccf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c4505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4505tl c4505tr
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4505t⟩
theorem c4505tl_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505tl.values = true := by
  decide +kernel
theorem c4505tr_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505tr.values = true := by
  decide +kernel
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4505tl c4505tr (by decide +kernel) c4505tl_closed c4505tr_closed
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 1078388477
noncomputable def c4506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe33cc0fec0c83f2c0fb0fe
noncomputable def c4506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4506tl c4506tr
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4506t⟩
theorem c4506tl_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506tl.values = true := by
  decide +kernel
theorem c4506tr_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506tr.values = true := by
  decide +kernel
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4506tl c4506tr (by decide +kernel) c4506tl_closed c4506tr_closed
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 1078396477
noncomputable def c4507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cc3f30ff000c0cf00fc0c0c
noncomputable def c4507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe33cc0fe0ff7032c0fb0fe
noncomputable def c4507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4507tl c4507tr
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4507t⟩
theorem c4507tl_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tl.values = true := by
  decide +kernel
theorem c4507tr_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tr.values = true := by
  decide +kernel
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4507tl c4507tr (by decide +kernel) c4507tl_closed c4507tr_closed
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 1081444477
noncomputable def c4508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4fccff300f13333ccc00c0c0cf0303cc
noncomputable def c4508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303fb0fe33cf0320fc4ff1ffc703e
noncomputable def c4508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4508tl c4508tr
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4508t⟩
theorem c4508tl_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tl.values = true := by
  decide +kernel
theorem c4508tr_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tr.values = true := by
  decide +kernel
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4508tl c4508tr (by decide +kernel) c4508tl_closed c4508tr_closed
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 2364644477
noncomputable def c4509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8fcc03c43f10330ccc00c03f030303cc
noncomputable def c4509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3c3fecff8cf3c0f80fe0fc8ff200fb0fe
noncomputable def c4509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4509tl c4509tr
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4509t⟩
theorem c4509tl_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509tl.values = true := by
  decide +kernel
theorem c4509tr_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509tr.values = true := by
  decide +kernel
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4509tl c4509tr (by decide +kernel) c4509tl_closed c4509tr_closed
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
noncomputable def c4510M : Machine 4 := unpackMachine4 4924644477
noncomputable def c4510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4510tl c4510tr
noncomputable def c4510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4510t⟩
theorem c4510tl_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510tl.values = true := by
  decide +kernel
theorem c4510tr_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510tr.values = true := by
  decide +kernel
theorem c4510t_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4510tl c4510tr (by decide +kernel) c4510tl_closed c4510tr_closed
noncomputable def c4510 : VerifiedNonhalting4 := ⟨c4510M,
  GhostNGram.check_neverHalts c4510M c4510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4510t_closed)⟩
noncomputable def c4511M : Machine 4 := unpackMachine4 6204644477
noncomputable def c4511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f203c43f1c0c8ccc0f303f000c00f03030fcc
noncomputable def c4511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf30fcc00f0ffb3fec0f80fec3f8033
noncomputable def c4511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4511tl c4511tr
noncomputable def c4511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4511t⟩
theorem c4511tl_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511tl.values = true := by
  decide +kernel
theorem c4511tr_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511tr.values = true := by
  decide +kernel
theorem c4511t_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4511tl c4511tr (by decide +kernel) c4511tl_closed c4511tr_closed
noncomputable def c4511 : VerifiedNonhalting4 := ⟨c4511M,
  GhostNGram.check_neverHalts c4511M c4511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4511t_closed)⟩
noncomputable def c4512M : Machine 4 := unpackMachine4 8764644477
noncomputable def c4512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3332c3c83f13f300f1c0c8f0c33303f000c033030303cc
noncomputable def c4512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf30ffb3fe0fcf33e03f8ff20fcb3f2c0fb0fe
noncomputable def c4512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4512tl c4512tr
noncomputable def c4512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4512t⟩
theorem c4512tl_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tl.values = true := by
  decide +kernel
theorem c4512tr_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tr.values = true := by
  decide +kernel
theorem c4512t_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4512tl c4512tr (by decide +kernel) c4512tl_closed c4512tr_closed
noncomputable def c4512 : VerifiedNonhalting4 := ⟨c4512M,
  GhostNGram.check_neverHalts c4512M c4512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4512t_closed)⟩
noncomputable def c4513M : Machine 4 := unpackMachine4 11324644477
noncomputable def c4513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf20cc83f1c0cb3323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf3cff80f30fcc0fec3fb03ecfc8ff2ccf83fe
noncomputable def c4513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4513tl c4513tr
noncomputable def c4513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4513t⟩
theorem c4513tl_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513tl.values = true := by
  decide +kernel
theorem c4513tr_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513tr.values = true := by
  decide +kernel
theorem c4513t_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4513tl c4513tr (by decide +kernel) c4513tl_closed c4513tr_closed
noncomputable def c4513 : VerifiedNonhalting4 := ⟨c4513M,
  GhostNGram.check_neverHalts c4513M c4513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4513t_closed)⟩
noncomputable def c4514M : Machine 4 := unpackMachine4 12604644477
noncomputable def c4514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0c80f10fc73320f30f0c33303f000c00f03030fcc
noncomputable def c4514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf3cff83330fcc0fec3fb03ecfc8ff2ccf83fe
noncomputable def c4514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4514tl c4514tr
noncomputable def c4514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4514t⟩
theorem c4514tl_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tl.values = true := by
  decide +kernel
theorem c4514tr_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tr.values = true := by
  decide +kernel
theorem c4514t_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4514tl c4514tr (by decide +kernel) c4514tl_closed c4514tr_closed
noncomputable def c4514 : VerifiedNonhalting4 := ⟨c4514M,
  GhostNGram.check_neverHalts c4514M c4514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4514t_closed)⟩
noncomputable def c4515M : Machine 4 := unpackMachine4 15164644477
noncomputable def c4515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4515tl c4515tr
noncomputable def c4515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4515t⟩
theorem c4515tl_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tl.values = true := by
  decide +kernel
theorem c4515tr_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tr.values = true := by
  decide +kernel
theorem c4515t_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4515tl c4515tr (by decide +kernel) c4515tl_closed c4515tr_closed
noncomputable def c4515 : VerifiedNonhalting4 := ⟨c4515M,
  GhostNGram.check_neverHalts c4515M c4515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4515t_closed)⟩
noncomputable def c4516M : Machine 4 := unpackMachine4 17724644477
noncomputable def c4516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc80f10fc703233303cc00c03f03030fcc
noncomputable def c4516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffe33cc3f333f83fec0f80fec3fb3fe
noncomputable def c4516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4516tl c4516tr
noncomputable def c4516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4516t⟩
theorem c4516tl_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516tl.values = true := by
  decide +kernel
theorem c4516tr_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516tr.values = true := by
  decide +kernel
theorem c4516t_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4516tl c4516tr (by decide +kernel) c4516tl_closed c4516tr_closed
noncomputable def c4516 : VerifiedNonhalting4 := ⟨c4516M,
  GhostNGram.check_neverHalts c4516M c4516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4516t_closed)⟩
noncomputable def c4517M : Machine 4 := unpackMachine4 19004644477
noncomputable def c4517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff2f3c83f2c0c80f10fc4cf23f33ccc0f30c0c00c03f03333fcc
noncomputable def c4517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33cf3fef0cf0fec0f80fe0ffbcf3
noncomputable def c4517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4517tl c4517tr
noncomputable def c4517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4517t⟩
theorem c4517tl_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tl.values = true := by
  decide +kernel
theorem c4517tr_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tr.values = true := by
  decide +kernel
theorem c4517t_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4517tl c4517tr (by decide +kernel) c4517tl_closed c4517tr_closed
noncomputable def c4517 : VerifiedNonhalting4 := ⟨c4517M,
  GhostNGram.check_neverHalts c4517M c4517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4517t_closed)⟩
noncomputable def c4518M : Machine 4 := unpackMachine4 21564644477
noncomputable def c4518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4518tl c4518tr
noncomputable def c4518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4518t⟩
theorem c4518tl_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tl.values = true := by
  decide +kernel
theorem c4518tr_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tr.values = true := by
  decide +kernel
theorem c4518t_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4518tl c4518tr (by decide +kernel) c4518tl_closed c4518tr_closed
noncomputable def c4518 : VerifiedNonhalting4 := ⟨c4518M,
  GhostNGram.check_neverHalts c4518M c4518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4518t_closed)⟩
noncomputable def c4519M : Machine 4 := unpackMachine4 22844644477
noncomputable def c4519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4519tl c4519tr
noncomputable def c4519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4519t⟩
theorem c4519tl_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519tl.values = true := by
  decide +kernel
theorem c4519tr_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519tr.values = true := by
  decide +kernel
theorem c4519t_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4519tl c4519tr (by decide +kernel) c4519tl_closed c4519tr_closed
noncomputable def c4519 : VerifiedNonhalting4 := ⟨c4519M,
  GhostNGram.check_neverHalts c4519M c4519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4519t_closed)⟩
noncomputable def c4520M : Machine 4 := unpackMachine4 24124644477
noncomputable def c4520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4520tl c4520tr
noncomputable def c4520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4520t⟩
theorem c4520tl_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520tl.values = true := by
  decide +kernel
theorem c4520tr_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520tr.values = true := by
  decide +kernel
theorem c4520t_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4520tl c4520tr (by decide +kernel) c4520tl_closed c4520tr_closed
noncomputable def c4520 : VerifiedNonhalting4 := ⟨c4520M,
  GhostNGram.check_neverHalts c4520M c4520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4520t_closed)⟩
noncomputable def c4521M : Machine 4 := unpackMachine4 25404644477
noncomputable def c4521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4521tl c4521tr
noncomputable def c4521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4521t⟩
theorem c4521tl_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tl.values = true := by
  decide +kernel
theorem c4521tr_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tr.values = true := by
  decide +kernel
theorem c4521t_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4521tl c4521tr (by decide +kernel) c4521tl_closed c4521tr_closed
noncomputable def c4521 : VerifiedNonhalting4 := ⟨c4521M,
  GhostNGram.check_neverHalts c4521M c4521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4521t_closed)⟩
noncomputable def c4522M : Machine 4 := unpackMachine4 1087844477
noncomputable def c4522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c4ccc00c03f030303cc
noncomputable def c4522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fec0f80fec3fb3fe
noncomputable def c4522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4522tl c4522tr
noncomputable def c4522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4522t⟩
theorem c4522tl_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tl.values = true := by
  decide +kernel
theorem c4522tr_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tr.values = true := by
  decide +kernel
theorem c4522t_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4522tl c4522tr (by decide +kernel) c4522tl_closed c4522tr_closed
noncomputable def c4522 : VerifiedNonhalting4 := ⟨c4522M,
  GhostNGram.check_neverHalts c4522M c4522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4522t_closed)⟩
noncomputable def c4523M : Machine 4 := unpackMachine4 1103852477
noncomputable def c4523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c800e00cc0f100c0c0c03303cd
noncomputable def c4523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4523t⟩
theorem c4523t_closed : every (GhostNGram.checkLocal c4523M c4523S 1) c4523t.values = true := by
  decide +kernel
noncomputable def c4523 : VerifiedNonhalting4 := ⟨c4523M,
  GhostNGram.check_neverHalts c4523M c4523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4523t_closed)⟩
noncomputable def c4524M : Machine 4 := unpackMachine4 1135852477
noncomputable def c4524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc40cdcfc70f10fc4ff1f3330cc3330c0c00c000c03300f1
noncomputable def c4524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0f8c33c3cc032c0c8fcd0f373cdff3403e
noncomputable def c4524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4524tl c4524tr
noncomputable def c4524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4524t⟩
theorem c4524tl_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tl.values = true := by
  decide +kernel
theorem c4524tr_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tr.values = true := by
  decide +kernel
theorem c4524t_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4524tl c4524tr (by decide +kernel) c4524tl_closed c4524tr_closed
noncomputable def c4524 : VerifiedNonhalting4 := ⟨c4524M,
  GhostNGram.check_neverHalts c4524M c4524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4524t_closed)⟩
noncomputable def c4525M : Machine 4 := unpackMachine4 1091060477
noncomputable def c4525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0cd0f3703200c40f100c0c30303000d
noncomputable def c4525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4525t⟩
theorem c4525t_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525t.values = true := by
  decide +kernel
noncomputable def c4525 : VerifiedNonhalting4 := ⟨c4525M,
  GhostNGram.check_neverHalts c4525M c4525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4525t_closed)⟩
noncomputable def c4526M : Machine 4 := unpackMachine4 3651076477
noncomputable def c4526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c803333cc00d00c0c0c03c43cd
noncomputable def c4526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4526t⟩
theorem c4526t_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526t.values = true := by
  decide +kernel
noncomputable def c4526 : VerifiedNonhalting4 := ⟨c4526M,
  GhostNGram.check_neverHalts c4526M c4526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4526t_closed)⟩
noncomputable def c4527M : Machine 4 := unpackMachine4 6211076477
noncomputable def c4527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cccf3003c3cd00c0c0c03c7032
noncomputable def c4527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4527t⟩
theorem c4527t_closed : every (GhostNGram.checkLocal c4527M c4527S 1) c4527t.values = true := by
  decide +kernel
noncomputable def c4527 : VerifiedNonhalting4 := ⟨c4527M,
  GhostNGram.check_neverHalts c4527M c4527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4527t_closed)⟩
noncomputable def c4528M : Machine 4 := unpackMachine4 8771076477
noncomputable def c4528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf0f2cfc8ff3c0c80f10f34c0c00c03303c33332
noncomputable def c4528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4528t⟩
theorem c4528t_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528t.values = true := by
  decide +kernel
noncomputable def c4528 : VerifiedNonhalting4 := ⟨c4528M,
  GhostNGram.check_neverHalts c4528M c4528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4528t_closed)⟩
noncomputable def c4529M : Machine 4 := unpackMachine4 10051076477
noncomputable def c4529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703233cc33100c0cf030300f1
noncomputable def c4529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4529t⟩
theorem c4529t_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529t.values = true := by
  decide +kernel
noncomputable def c4529 : VerifiedNonhalting4 := ⟨c4529M,
  GhostNGram.check_neverHalts c4529M c4529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4529t_closed)⟩
noncomputable def c4530M : Machine 4 := unpackMachine4 12611076477
noncomputable def c4530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf3f20cccff3ccc83cdc0c8f0c00c0c0c03c70f2
noncomputable def c4530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4530t⟩
theorem c4530t_closed : every (GhostNGram.checkLocal c4530M c4530S 1) c4530t.values = true := by
  decide +kernel
noncomputable def c4530 : VerifiedNonhalting4 := ⟨c4530M,
  GhostNGram.check_neverHalts c4530M c4530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4530t_closed)⟩
noncomputable def c4531M : Machine 4 := unpackMachine4 15171076477
noncomputable def c4531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc0c8cf303c403030303cd
noncomputable def c4531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4531t⟩
theorem c4531t_closed : every (GhostNGram.checkLocal c4531M c4531S 1) c4531t.values = true := by
  decide +kernel
noncomputable def c4531 : VerifiedNonhalting4 := ⟨c4531M,
  GhostNGram.check_neverHalts c4531M c4531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4531t_closed)⟩
noncomputable def c4532M : Machine 4 := unpackMachine4 16451076477
noncomputable def c4532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd33c7cf130340f100c0c0cf0330f1
noncomputable def c4532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcf303ff0333f37fcdc0c8cf3
noncomputable def c4532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4532tl c4532tr
noncomputable def c4532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4532t⟩
theorem c4532tl_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tl.values = true := by
  decide +kernel
theorem c4532tr_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tr.values = true := by
  decide +kernel
theorem c4532t_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4532tl c4532tr (by decide +kernel) c4532tl_closed c4532tr_closed
noncomputable def c4532 : VerifiedNonhalting4 := ⟨c4532M,
  GhostNGram.check_neverHalts c4532M c4532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4532t_closed)⟩
noncomputable def c4533M : Machine 4 := unpackMachine4 19011076477
noncomputable def c4533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370cd33370f100c0c0c03c40cd
noncomputable def c4533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf3c0c8c33f0cc03f
noncomputable def c4533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4533tl c4533tr
noncomputable def c4533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4533t⟩
theorem c4533tl_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tl.values = true := by
  decide +kernel
theorem c4533tr_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tr.values = true := by
  decide +kernel
theorem c4533t_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4533tl c4533tr (by decide +kernel) c4533tl_closed c4533tr_closed
noncomputable def c4533 : VerifiedNonhalting4 := ⟨c4533M,
  GhostNGram.check_neverHalts c4533M c4533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4533t_closed)⟩
noncomputable def c4534M : Machine 4 := unpackMachine4 1091092477
noncomputable def c4534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cccb0f2cfc80f10f34c0c00c03303c33032
noncomputable def c4534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4534t⟩
theorem c4534t_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534t.values = true := by
  decide +kernel
noncomputable def c4534 : VerifiedNonhalting4 := ⟨c4534M,
  GhostNGram.check_neverHalts c4534M c4534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4534t_closed)⟩
noncomputable def c4535M : Machine 4 := unpackMachine4 1091100477
noncomputable def c4535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303c43cdc0c8c0c00c0cf03fc0331
noncomputable def c4535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4535t⟩
theorem c4535t_closed : every (GhostNGram.checkLocal c4535M c4535S 1) c4535t.values = true := by
  decide +kernel
noncomputable def c4535 : VerifiedNonhalting4 := ⟨c4535M,
  GhostNGram.check_neverHalts c4535M c4535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4535t_closed)⟩
noncomputable def c4536M : Machine 4 := unpackMachine4 1097508477
noncomputable def c4536tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000e3a4a06d288dd5b34b4a2d756cd23690000281b4a20001430002b5c7b2400000000602d228000180000a0001432d288007b34
noncomputable def c4536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x236900ed7452da4eab5d14b693aad8b98da4eab62e4b6900ed7458da4000e2e4b6900ed8b98da4000dc5400000ed7150000eab5c5636900ed8b9
noncomputable def c4536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784099981077) c4536tll c4536tlr
noncomputable def c4536trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b1daeaca946c76bab2805b55ae91e016c01bab2a51b006eaca000156b8e0a51b000091e01540000e0a5150000382000076b8e0805b1dae91e
noncomputable def c4536trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5d56dbb4a2d755b6ed2880076ab000a3755b6ed288dd56db946d56ba55800035c7483946d56bab2a51b006e956946c76ba55800280076ab
noncomputable def c4536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24517470922) c4536trl c4536trr
noncomputable def c4536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433428936517) c4536tl c4536tr
noncomputable def c4536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7546ead5ae3b5c01b9d5680ed6b8e001c0018000), (unpackWindows 7 3 5 0x128d805b46d22da569440028000), c4536t⟩
theorem c4536tll_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tll.values = true := by
  decide +kernel
theorem c4536tlr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tlr.values = true := by
  decide +kernel
theorem c4536tl_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784099981077) c4536tll c4536tlr (by decide +kernel) c4536tll_closed c4536tlr_closed
theorem c4536trl_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536trl.values = true := by
  decide +kernel
theorem c4536trr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536trr.values = true := by
  decide +kernel
theorem c4536tr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24517470922) c4536trl c4536trr (by decide +kernel) c4536trl_closed c4536trr_closed
theorem c4536t_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433428936517) c4536tl c4536tr (by decide +kernel) c4536tl_closed c4536tr_closed
noncomputable def c4536 : VerifiedNonhalting4 := ⟨c4536M,
  GhostNGram.check_neverHalts c4536M c4536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4536t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
