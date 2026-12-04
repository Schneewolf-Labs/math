import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3429M : Machine 4 := unpackMachine4 15167047477
noncomputable def c3429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f2f0fbc33f3f00f100c3c3c33f3c32
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3429t⟩
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  decide +kernel
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 15170255477
noncomputable def c3430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcff20fcb3f2ffc8c323337ccd03c4030c0f3c3cc3c7c32
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3430t⟩
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  decide +kernel
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 15170263477
noncomputable def c3431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb00d3337ccd00c40f100c3c30f0f30f1
noncomputable def c3431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33fcff2c3c83f2cfcbff2
noncomputable def c3431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3431tl c3431tr
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3431t⟩
theorem c3431tl_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tl.values = true := by
  decide +kernel
theorem c3431tr_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tr.values = true := by
  decide +kernel
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3431tl c3431tr (by decide +kernel) c3431tl_closed c3431tr_closed
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 15170279477
noncomputable def c3432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c30f0f30f1
noncomputable def c3432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fcbc33
noncomputable def c3432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3432tl c3432tr
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3432t⟩
theorem c3432tl_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tl.values = true := by
  decide +kernel
theorem c3432tr_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432tr.values = true := by
  decide +kernel
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3432tl c3432tr (by decide +kernel) c3432tl_closed c3432tr_closed
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 15170295477
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0ffcf2f0c8cf20fc8ccdfcf00f10cf0030f0c3c3c3cf3ccd
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 15170303477
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x148d247400046922813bd60026474000499491d01df48d2320000000328100000000600077800058c01df26523200003292281
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf1a49e5deb38000483000e000de5c003b2927973bd60000e080000065382000e99328f4003b291a3d000f1a468f40005245382
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079291949) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x148d24ca4692652404ca348b2914c9800240018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 2) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 2) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 2) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079291949) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 15170335477
noncomputable def c3435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0cccfd00c3c3c03c7cfd
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3435t⟩
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  decide +kernel
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 15170359477
noncomputable def c3436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffc320fcbc3303c4cfd00c3c30f0f3cfd
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3436t⟩
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  decide +kernel
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 15237447477
noncomputable def c3437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fccce3fcbff2f3383f230cbc3203c4030c0f3c3cc3c73f2
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3437t⟩
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  decide +kernel
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 15243847477
noncomputable def c3438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c403200c3c3c03c7c32
noncomputable def c3438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fcccec0380cec33bcce
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3438t⟩
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tl.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tr.values = true := by
  decide +kernel
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 15259847477
noncomputable def c3439tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x139ce07800052703820000ca40e08ef5800981e3bd60000e08000006538200000000600077800058c0000000ca040004e70382
noncomputable def c3439tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf065270c003ce739c3000f49ce70c003b2939c3000e98328f9eb380004830000ca4e078000419481e01de04c18b80038003797
noncomputable def c3439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86456350) c3439tl c3439tr
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4194652749ce73981304c1800240018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3439t⟩
theorem c3439tl_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439tl.values = true := by
  decide +kernel
theorem c3439tr_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439tr.values = true := by
  decide +kernel
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86456350) c3439tl c3439tr (by decide +kernel) c3439tl_closed c3439tr_closed
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 15269447477
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33fbcfef0cfc3200c3c3c03c43f2
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 15275847477
noncomputable def c3441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc33f0c83f200c3c3c03c7c3e
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3441t⟩
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  decide +kernel
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 15285447477
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff0fc8cfef3fbffc03c43fc00c3c3c3ff3c32
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 15291847477
noncomputable def c3443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffc3333fcffef3f83fefffbc3ef0c83f2fff0030f0f3cfc03c4cfe
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3443t⟩
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  decide +kernel
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 15295047477
noncomputable def c3444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff3fbc33f3ffc3ef0c83f2f3f0030f0f0cfc03c4cfe
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3444t⟩
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  decide +kernel
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 15298247477
noncomputable def c3445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffc3200c3c3c03c43f2
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3445t⟩
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  decide +kernel
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 14155847497
noncomputable def c3446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbcf100c83f203c70f100c3030f0f0cf1
noncomputable def c3446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce300fc030f3b3ce00380cec338fce
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3446t⟩
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tl.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tr.values = true := by
  decide +kernel
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 14159047497
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f0f00f100c303030f30f1
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3f3bfceffc83cecf3bc03
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 14187847497
noncomputable def c3448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f3c7c3203c4030c0c3c3c33c7c3e
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3448t⟩
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  decide +kernel
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 14191047497
noncomputable def c3449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00ccf1f3c7c3c00c303003c43f2
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3449t⟩
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  decide +kernel
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 14207047497
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f100fcbf3fc003c4f0f1fc0f033fc000c3c0303c0f0f3fc
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0c3fcf0ff3cffbf3fefc00ff0ff
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 14210255497
noncomputable def c3451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0f13337ccdf0f303100c3c30c0f00f1
noncomputable def c3451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33ffff20fcb3f23fc8c03
noncomputable def c3451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3451tl c3451tr
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3451t⟩
theorem c3451tl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tl.values = true := by
  decide +kernel
theorem c3451tr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tr.values = true := by
  decide +kernel
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3451tl c3451tr (by decide +kernel) c3451tl_closed c3451tr_closed
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 14210295497
noncomputable def c3452tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf3cf0ffc3c3c0cc0f3000c0c30f0c3f30
noncomputable def c3452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373f1c03730dccc40f1f3f3ffcc0c70f1
noncomputable def c3452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3452tll c3452tlr
noncomputable def c3452trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f00fcf20fc8ff23f37fcd3337ccdcf34cf2
noncomputable def c3452trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffff0fc3f330fcc33f0ff3f
noncomputable def c3452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c3452trl c3452trr
noncomputable def c3452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3452tl c3452tr
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3452t⟩
theorem c3452tll_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tll.values = true := by
  decide +kernel
theorem c3452tlr_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tlr.values = true := by
  decide +kernel
theorem c3452tl_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3452tll c3452tlr (by decide +kernel) c3452tll_closed c3452tlr_closed
theorem c3452trl_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452trl.values = true := by
  decide +kernel
theorem c3452trr_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452trr.values = true := by
  decide +kernel
theorem c3452tr_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c3452trl c3452trr (by decide +kernel) c3452trl_closed c3452trr_closed
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3452tl c3452tr (by decide +kernel) c3452tl_closed c3452tr_closed
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 14210303497
noncomputable def c3453tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de3b498b5eba8003b3d0001265a47400032d228100011b48a040005a3691d7ad00000a04077c9968c801df68da320077800058c00000000601757800018001de01da3200000003281
noncomputable def c3453tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b2d2797000f1b49e5c00380037973bd6000100deba8000797000e3b49e5c000006538200016914e08003c6d1b3d000e3b46cf4003b2d1b3d3bd601da554ef58005aa2
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034210109) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d265803b46d265a43b4a368b2d11da369300018000), (unpackWindows 5 3 5 0x3d7501de77ac0038000), c3453t⟩
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tl.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tr.values = true := by
  decide +kernel
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034210109) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 14210375497
noncomputable def c3454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c43fc00c3c30f0f0ffc
noncomputable def c3454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc3f2f3f4cf2f3cbc03
noncomputable def c3454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3454tl c3454tr
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3454t⟩
theorem c3454tl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tl.values = true := by
  decide +kernel
theorem c3454tr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tr.values = true := by
  decide +kernel
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3454tl c3454tr (by decide +kernel) c3454tl_closed c3454tr_closed
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 14210383497
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f10fc4cfdf3f3ffc00c3c30f0f3031
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fcbc03fff4cf2f3cbc3f
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 14274247497
noncomputable def c3456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc033fcbff2f00f0320fc80f100c3c3cc3c73f2
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3456t⟩
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  decide +kernel
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 14338247497
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff003ffc8003f00c3f2cfc80f100c3c3cc3c4ff2
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 14466247497
noncomputable def c3458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc03f0f003030f00f1
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3458t⟩
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  decide +kernel
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 14530271497
noncomputable def c3459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c034c0df0370f100c3c3c03c400d
noncomputable def c3459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffff20fcb3f23fc8c03
noncomputable def c3459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3459tl c3459tr
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3459t⟩
theorem c3459tl_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459tl.values = true := by
  decide +kernel
theorem c3459tr_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459tr.values = true := by
  decide +kernel
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3459tl c3459tr (by decide +kernel) c3459tl_closed c3459tr_closed
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 14530295497
noncomputable def c3460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff0343f2300c0f10034c3c00c003cf0f0c0d
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3460t⟩
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  decide +kernel
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 14530303497
noncomputable def c3461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c3461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c3461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3461tll c3461tlr
noncomputable def c3461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f2f334fcdff343f2
noncomputable def c3461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c3461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3461trl c3461trr
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3461t⟩
theorem c3461tll_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tll.values = true := by
  decide +kernel
theorem c3461tlr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tlr.values = true := by
  decide +kernel
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3461tll c3461tlr (by decide +kernel) c3461tll_closed c3461tlr_closed
theorem c3461trl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461trl.values = true := by
  decide +kernel
theorem c3461trr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461trr.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3461trl c3461trr (by decide +kernel) c3461trl_closed c3461trr_closed
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 14530319497
noncomputable def c3462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c3462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0dfc340cd03c4c0df3f3ffc00c7c0d
noncomputable def c3462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3462tll c3462tlr
noncomputable def c3462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c303fc0fcc303c83f20f34fcdff37c03
noncomputable def c3462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c3462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3462trl c3462trr
noncomputable def c3462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3462tl c3462tr
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3462t⟩
theorem c3462tll_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tll.values = true := by
  decide +kernel
theorem c3462tlr_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tlr.values = true := by
  decide +kernel
theorem c3462tl_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3462tll c3462tlr (by decide +kernel) c3462tll_closed c3462tlr_closed
theorem c3462trl_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462trl.values = true := by
  decide +kernel
theorem c3462trr_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462trr.values = true := by
  decide +kernel
theorem c3462tr_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3462trl c3462trr (by decide +kernel) c3462trl_closed c3462trr_closed
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3462tl c3462tr (by decide +kernel) c3462tl_closed c3462tr_closed
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 14530351497
noncomputable def c3463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00cc3d00c3c3c03c7c3d
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3463t⟩
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  decide +kernel
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 14530375497
noncomputable def c3464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c3464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3f2f0f4cfdf3f7c03
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3464t⟩
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tl.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tr.values = true := by
  decide +kernel
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 14530383497
noncomputable def c3465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc00c3c30f0f00f1
noncomputable def c3465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fcbc030ff4ffdfff7c3f
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3465t⟩
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tl.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tr.values = true := by
  decide +kernel
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 14530399497
noncomputable def c3466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f2f00c0ff03c4c3d00c0c3cf0f3c3d
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3466t⟩
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  decide +kernel
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 14603847497
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c0c83f2cfcb0f100c3c3c03c4032
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffc0e003b00e3038c03
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 14607047497
noncomputable def c3468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fcc0ef03b00330cbc3200c3c3c03c43f2
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3468t⟩
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  decide +kernel
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 14613447497
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff303bc0e300c0f10fc8c3c00c003cf0f000e
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 14619847497
noncomputable def c3470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fcc0ef038c0300c83f200c3c3c03c400e
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3470t⟩
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  decide +kernel
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 14635847497
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef00fc3200c3c3c03c43f2
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 14639047497
noncomputable def c3472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3ef00c3f200c3c3c03c4c3e
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3472t⟩
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  decide +kernel
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 14655047497
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef00c0ff03c43f200c0c3cf0f0c3e
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 14658295497
noncomputable def c3474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c3474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337ffc3cf3f3cf3f00f1
noncomputable def c3474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c3474tll c3474tlr
noncomputable def c3474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff03ff343f2f00ccc3
noncomputable def c3474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c3474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3474trl c3474trr
noncomputable def c3474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3474tl c3474tr
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3474t⟩
theorem c3474tll_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tll.values = true := by
  decide +kernel
theorem c3474tlr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tlr.values = true := by
  decide +kernel
theorem c3474tl_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c3474tll c3474tlr (by decide +kernel) c3474tll_closed c3474tlr_closed
theorem c3474trl_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474trl.values = true := by
  decide +kernel
theorem c3474trr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474trr.values = true := by
  decide +kernel
theorem c3474tr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3474trl c3474trr (by decide +kernel) c3474trl_closed c3474trr_closed
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3474tl c3474tr (by decide +kernel) c3474tl_closed c3474tr_closed
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 14658303497
noncomputable def c3475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c3475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c3475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3475tll c3475tlr
noncomputable def c3475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f2f334fcdff343f2
noncomputable def c3475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c3475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3475trl c3475trr
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3475t⟩
theorem c3475tll_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tll.values = true := by
  decide +kernel
theorem c3475tlr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tlr.values = true := by
  decide +kernel
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3475tll c3475tlr (by decide +kernel) c3475tll_closed c3475tlr_closed
theorem c3475trl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475trl.values = true := by
  decide +kernel
theorem c3475trr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475trr.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3475trl c3475trr (by decide +kernel) c3475trl_closed c3475trr_closed
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 14658375497
noncomputable def c3476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00fcfd0fc8c3f03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3476t⟩
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476t.values = true := by
  decide +kernel
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 14658383497
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff43f2f00fc3f
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 14786295497
noncomputable def c3478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cccfff0cfccd0fc8cf303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3478t⟩
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  decide +kernel
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 14786303497
noncomputable def c3479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c3479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c3479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3479tll c3479tlr
noncomputable def c3479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccc0f2f334fcdff343f2
noncomputable def c3479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c3479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3479trl c3479trr
noncomputable def c3479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3479tl c3479tr
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3479t⟩
theorem c3479tll_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tll.values = true := by
  decide +kernel
theorem c3479tlr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tlr.values = true := by
  decide +kernel
theorem c3479tl_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3479tll c3479tlr (by decide +kernel) c3479tll_closed c3479tlr_closed
theorem c3479trl_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479trl.values = true := by
  decide +kernel
theorem c3479trr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479trr.values = true := by
  decide +kernel
theorem c3479tr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3479trl c3479trr (by decide +kernel) c3479trl_closed c3479trr_closed
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3479tl c3479tr (by decide +kernel) c3479tl_closed c3479tr_closed
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 14786375497
noncomputable def c3480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3f233f7cfdf0ccffcfff3c3c00c3c300ff00f1
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3480t⟩
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  decide +kernel
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 14786383497
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 14853447497
noncomputable def c3482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffcceffc8cce30cf3f2c3c43f2f0c4030c0f3c3c03c4ff2
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3482t⟩
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  decide +kernel
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 14859847497
noncomputable def c3483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c3c3cf0c70f1
noncomputable def c3483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcceffcb00e3338c33
noncomputable def c3483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3483tl c3483tr
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3483t⟩
theorem c3483tl_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tl.values = true := by
  decide +kernel
theorem c3483tr_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tr.values = true := by
  decide +kernel
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3483tl c3483tr (by decide +kernel) c3483tl_closed c3483tr_closed
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 14875847497
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc40e08000327681e01ea5b32784000006538200013b40e0807ad9939d901eac9ce765eb4800028100000000600077800058c0000000ca0407ace739d9
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf39dab0c003d998ac33bd6000120c0038003797000ec9dab0c003d993b56000ec9ced5807780b662e00016662078ef58005b26000e5b330f8003ce73b56
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274334) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1666273b3276016d39cd939d9932d9800140018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274334) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 14885447497
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33fbcfef0cc0f100c3c3cf0c43f2
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 14891847497
noncomputable def c3486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3486t⟩
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  decide +kernel
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 14901447497
noncomputable def c3487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe0fc8cfef0cfffcf0c43fc00c3c3c3ff00f1
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3487t⟩
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  decide +kernel
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 14914247497
noncomputable def c3488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3303c4030f0f3c32
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3488t⟩
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  decide +kernel
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 14978247497
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff03c4030f0f03f2
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 15106295497
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0cf0f3c00c3c30f0f3f3c
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccff0fcbc3303c4ccdf334cf3
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 15106303497
noncomputable def c3491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c3491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff003103c4c0d
noncomputable def c3491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3491tll c3491tlr
noncomputable def c3491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c3491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c3491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3491trl c3491trr
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3491t⟩
theorem c3491tll_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tll.values = true := by
  decide +kernel
theorem c3491tlr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tlr.values = true := by
  decide +kernel
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3491tll c3491tlr (by decide +kernel) c3491tll_closed c3491tlr_closed
theorem c3491trl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491trl.values = true := by
  decide +kernel
theorem c3491trr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491trr.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3491trl c3491trr (by decide +kernel) c3491trl_closed c3491trr_closed
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 15106319497
noncomputable def c3492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc00f000c3c30fcc0cf0
noncomputable def c3492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffcfcf0cfcf3f3ffc
noncomputable def c3492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3492tll c3492tlr
noncomputable def c3492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc333fccc3f20f34fcdff37c33
noncomputable def c3492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c3492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3492trl c3492trr
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3492t⟩
theorem c3492tll_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tll.values = true := by
  decide +kernel
theorem c3492tlr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tlr.values = true := by
  decide +kernel
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3492tll c3492tlr (by decide +kernel) c3492tll_closed c3492tlr_closed
theorem c3492trl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492trl.values = true := by
  decide +kernel
theorem c3492trr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492trr.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3492trl c3492trr (by decide +kernel) c3492trl_closed c3492trr_closed
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 15106375497
noncomputable def c3493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc3f233f7cfdf0cfffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3493t⟩
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  decide +kernel
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 15106383497
noncomputable def c3494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc4cfd33f3cfc00c3c30f0f3ffc
noncomputable def c3494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c3494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3494tl c3494tr
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3494t⟩
theorem c3494tl_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tl.values = true := by
  decide +kernel
theorem c3494tr_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tr.values = true := by
  decide +kernel
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3494tl c3494tr (by decide +kernel) c3494tl_closed c3494tr_closed
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 15106399497
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fc3f2f0cccff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 15170295497
noncomputable def c3496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd03c4ccdf3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c3496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfff3cff3333cc3f23f37fcdf0ccff3
noncomputable def c3496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3496tl c3496tr
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3496t⟩
theorem c3496tl_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tl.values = true := by
  decide +kernel
theorem c3496tr_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tr.values = true := by
  decide +kernel
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3496tl c3496tr (by decide +kernel) c3496tl_closed c3496tr_closed
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 15170303497
noncomputable def c3497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c3497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c3497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3497tll c3497tlr
noncomputable def c3497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccc0f2f334fcdff343f2
noncomputable def c3497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c3497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3497trl c3497trr
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3497t⟩
theorem c3497tll_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tll.values = true := by
  decide +kernel
theorem c3497tlr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tlr.values = true := by
  decide +kernel
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3497tll c3497tlr (by decide +kernel) c3497tll_closed c3497tlr_closed
theorem c3497trl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497trl.values = true := by
  decide +kernel
theorem c3497trr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497trr.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3497trl c3497trr (by decide +kernel) c3497trl_closed c3497trr_closed
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 15170319497
noncomputable def c3498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccdfff3f3cf3f00f1ffc3cf03fc3f3000c3c3033c3c3c
noncomputable def c3498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffffcff33f3cfc33ff343f20ccfc3f
noncomputable def c3498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3498tl c3498tr
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3498t⟩
theorem c3498tl_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tl.values = true := by
  decide +kernel
theorem c3498tr_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tr.values = true := by
  decide +kernel
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3498tl c3498tr (by decide +kernel) c3498tl_closed c3498tr_closed
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 15170375497
noncomputable def c3499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f43f2f0cfffc03c43fc00c3c3c3ff0cfd
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3499t⟩
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  decide +kernel
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 15170383497
noncomputable def c3500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c3500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c3500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3500tl c3500tr
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3500t⟩
theorem c3500tl_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tl.values = true := by
  decide +kernel
theorem c3500tr_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tr.values = true := by
  decide +kernel
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3500tl c3500tr (by decide +kernel) c3500tl_closed c3500tr_closed
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 15170399497
noncomputable def c3501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fc3f2f0cccff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3501t⟩
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  decide +kernel
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 15237447497
noncomputable def c3502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c43f2cfcbc3c00c003cc0f00f1
noncomputable def c3502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcce033b0ce3338c33
noncomputable def c3502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3502tl c3502tr
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3502t⟩
theorem c3502tl_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tl.values = true := by
  decide +kernel
theorem c3502tr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tr.values = true := by
  decide +kernel
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3502tl c3502tr (by decide +kernel) c3502tl_closed c3502tr_closed
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 15243847497
noncomputable def c3503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fcb0f100c3c3c03c4032
noncomputable def c3503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fcccec0380cec33bcce
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3503t⟩
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tl.values = true := by
  decide +kernel
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tr.values = true := by
  decide +kernel
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 15253447497
noncomputable def c3504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03f3803f2003c40cf13c3380f3c0fcf0f03c000c00f300ccf0ff3c
noncomputable def c3504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff0ffccfff3fffcc33f33cfccf0f33ff3bf0333f3cff3f3
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3504t⟩
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504tl.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504tr.values = true := by
  decide +kernel
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 15259847497
noncomputable def c3505tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32003c4003200cc8f33c000c0f03c3f0f0ff3c
noncomputable def c3505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf38fcce00f3800ce03038330e0fc38f0ce
noncomputable def c3505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3505tll c3505tlr
noncomputable def c3505trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff333ffccc3c333ff383033fc0cffc33
noncomputable def c3505trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffff30c3fff3f30f3cffcf30cfcc3ff3
noncomputable def c3505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c3505trl c3505trr
noncomputable def c3505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c3505tl c3505tr
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3505t⟩
theorem c3505tll_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505tll.values = true := by
  decide +kernel
theorem c3505tlr_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505tlr.values = true := by
  decide +kernel
theorem c3505tl_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3505tll c3505tlr (by decide +kernel) c3505tll_closed c3505tlr_closed
theorem c3505trl_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505trl.values = true := by
  decide +kernel
theorem c3505trr_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505trr.values = true := by
  decide +kernel
theorem c3505tr_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c3505trl c3505trr (by decide +kernel) c3505trl_closed c3505trr_closed
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 2) c3505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c3505tl c3505tr (by decide +kernel) c3505tl_closed c3505tr_closed
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 15269447497
noncomputable def c3506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffcfef0cc3f200c3c3c03c4cfe
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3506t⟩
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  decide +kernel
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 15275847497
noncomputable def c3507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc33f0c83f200c3c3c03c7c3e
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3507t⟩
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  decide +kernel
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 15285447497
noncomputable def c3508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfef0cfffc03c43fc00c3c3c3ff03f2
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3508t⟩
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  decide +kernel
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 15291847497
noncomputable def c3509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0407ab72d9e4aceadcb679007a812d9e400000000600077800058cacea0002e92b3a812d9e4
noncomputable def c3509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eb96e5b3807aa5b96ceacea96e5b3807780096ae0000dcc4e0800025b989e000196e6278003812dcbe
noncomputable def c3509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c3509tll c3509tlr
noncomputable def c3509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6e000120eb3a80096de3bd6000120cf59b72dcd63d6604b735a759812dcd6000edcb735a759b72dcd6
noncomputable def c3509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf96e6b1e759e5b9ab7000e96e6b1e759a5b9ab73d660026ade7598009ab73d6696e6adcf59e5b9ab7
noncomputable def c3509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538327) c3509trl c3509trr
noncomputable def c3509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970747639502) c3509tl c3509tr
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e52dcb72d025a00240018000), (unpackWindows 7 3 5 0x159d407aceb33d6603bc0038000), c3509t⟩
theorem c3509tll_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509tll.values = true := by
  decide +kernel
theorem c3509tlr_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509tlr.values = true := by
  decide +kernel
theorem c3509tl_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c3509tll c3509tlr (by decide +kernel) c3509tll_closed c3509tlr_closed
theorem c3509trl_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509trl.values = true := by
  decide +kernel
theorem c3509trr_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509trr.values = true := by
  decide +kernel
theorem c3509tr_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538327) c3509trl c3509trr (by decide +kernel) c3509trl_closed c3509trr_closed
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 2) c3509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970747639502) c3509tl c3509tr (by decide +kernel) c3509tl_closed c3509tr_closed
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 15298247497
noncomputable def c3510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfff0cccff03c4030f0f03f2
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3510t⟩
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  decide +kernel
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 14082247537
noncomputable def c3511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f1fff00f10fcbcfc0ff3c3c00c03f033f0ffc
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3511t⟩
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  decide +kernel
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 14088671557
noncomputable def c3512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4ccdf33403100c3c30f0f00f1
noncomputable def c3512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33ffff20fcb3f23fcb00e
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3512t⟩
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tl.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tr.values = true := by
  decide +kernel
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 14104671557
noncomputable def c3513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4c310cc4f31f3c3c3c00c3c30fcc3f3c
noncomputable def c3513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff0ce30fcf3fc03b30e3f340f20fc80ce
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3513t⟩
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tl.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tr.values = true := by
  decide +kernel
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 14082295557
noncomputable def c3514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcccd0fcbf3c00c3c3c0cf00f1
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3514t⟩
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  decide +kernel
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 14082303557
noncomputable def c3515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c3515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f20c34ccd3f343f2
noncomputable def c3515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3515tl c3515tr
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3515t⟩
theorem c3515tl_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tl.values = true := by
  decide +kernel
theorem c3515tr_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tr.values = true := by
  decide +kernel
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3515tl c3515tr (by decide +kernel) c3515tl_closed c3515tr_closed
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 14085511557
noncomputable def c3516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8ccd3f3430e03c7cfcfff03f000c00f0f0f03f1
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3516t⟩
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  decide +kernel
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 14088711557
noncomputable def c3517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc830e03c4030f0f0ccd
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3517t⟩
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  decide +kernel
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 14091911557
noncomputable def c3518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f20c38c3f03c4ccd00c3c30f0f00f2
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3518t⟩
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  decide +kernel
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 14101511557
noncomputable def c3519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20c380f100c3c3cfcf0ccd
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3519t⟩
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  decide +kernel
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 14104711557
noncomputable def c3520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c3520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f23334fcd03c830e
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3520t⟩
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tl.values = true := by
  decide +kernel
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tr.values = true := by
  decide +kernel
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 14120711557
noncomputable def c3521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc833e0ff8cf100c3c3c03c4ccd
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3521t⟩
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  decide +kernel
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 14123911557
noncomputable def c3522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff3cf83f20cfbf3e33c8ccdf337c3c00c3c3003c7cf2
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3522t⟩
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  decide +kernel
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 14133511557
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8ccd3f3433e03c7cfcfff3c3c00c00f0fcf03f1
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 14136711557
noncomputable def c3524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20cf80f100c3c3cfcf0ccd
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  decide +kernel
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 14139911557
noncomputable def c3525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c3525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3f23334fcd03c833e
noncomputable def c3525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3525tl c3525tr
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3525t⟩
theorem c3525tl_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tl.values = true := by
  decide +kernel
theorem c3525tr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tr.values = true := by
  decide +kernel
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3525tl c3525tr (by decide +kernel) c3525tl_closed c3525tr_closed
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 14146319557
noncomputable def c3526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f3cfcfff03f000c00f033c0ff0
noncomputable def c3526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fc3f233343cd3f34303
noncomputable def c3526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3526tl c3526tr
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3526t⟩
theorem c3526tl_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526tl.values = true := by
  decide +kernel
theorem c3526tr_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526tr.values = true := by
  decide +kernel
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3526tl c3526tr (by decide +kernel) c3526tl_closed c3526tr_closed
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 14274319557
noncomputable def c3527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3f3ffc03c4ff000c3c3033c3c3c
noncomputable def c3527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fc3033f340f20fc8c3f
noncomputable def c3527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3527tl c3527tr
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527tl_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tl.values = true := by
  decide +kernel
theorem c3527tr_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tr.values = true := by
  decide +kernel
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3527tl c3527tr (by decide +kernel) c3527tl_closed c3527tr_closed
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 14466319557
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fc3f20f34fcd0c0c0f1f3f3ffcf0f003033c0ff0fcf0ccd
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 14530319557
noncomputable def c3529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c3529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f03c83f233343cd3f34303
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3529t⟩
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tl.values = true := by
  decide +kernel
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tr.values = true := by
  decide +kernel
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 14914319557
noncomputable def c3530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340f1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fc333f0fc3f2ff34cf23fc833f
noncomputable def c3530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3530tl c3530tr
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3530t⟩
theorem c3530tl_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tl.values = true := by
  decide +kernel
theorem c3530tr_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tr.values = true := by
  decide +kernel
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3530tl c3530tr (by decide +kernel) c3530tl_closed c3530tr_closed
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 15106319557
noncomputable def c3531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3cfcfff0ff000c00f033c3c3c
noncomputable def c3531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fc3f233343cd3f34333
noncomputable def c3531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3531tl c3531tr
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531tl_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531tl.values = true := by
  decide +kernel
theorem c3531tr_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531tr.values = true := by
  decide +kernel
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3531tl c3531tr (by decide +kernel) c3531tl_closed c3531tr_closed
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 15170319557
noncomputable def c3532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fc3f20f34fcd0ccc0f1f3f3ffcf0f003033c0ff0fcf0ccd
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3532t⟩
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  decide +kernel
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 15234319557
noncomputable def c3533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3ff0f0f3f3c33c3cf000c3c30fcc0ff0
noncomputable def c3533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f03c83f233343cd3f34333
noncomputable def c3533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3533tl c3533tr
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3533t⟩
theorem c3533tl_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tl.values = true := by
  decide +kernel
theorem c3533tr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tr.values = true := by
  decide +kernel
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3533tl c3533tr (by decide +kernel) c3533tl_closed c3533tr_closed
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 14111143557
noncomputable def c3534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7c3c00c0cf0f3c3c31
noncomputable def c3534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfccce3ff7ffd0fcbcce
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3534t⟩
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  decide +kernel
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 14143143557
noncomputable def c3535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7cfc00c3c3c33f3c31
noncomputable def c3535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffccfe3ff7ffd0fcbcfe
noncomputable def c3535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3535tl c3535tr
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3535t⟩
theorem c3535tl_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tl.values = true := by
  decide +kernel
theorem c3535tr_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tr.values = true := by
  decide +kernel
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3535tl c3535tr (by decide +kernel) c3535tl_closed c3535tr_closed
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 14088751557
noncomputable def c3536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0380f133f7c3c00c3c30c0c7cfd
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3536t⟩
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  decide +kernel
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 14082375557
noncomputable def c3537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f4ffd0fcbffc03c7cfc00c3c3c0ff03f1
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3537t⟩
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  decide +kernel
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 14082383557
noncomputable def c3538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff4ffd0fc80f10fc7cfc00c3c3cfff0cfd
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3538t⟩
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  decide +kernel
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 14146399557
noncomputable def c3539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c3c03f3cfc
noncomputable def c3539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f233f43fd3ff43c3
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3539t⟩
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tl.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tr.values = true := by
  decide +kernel
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 14466399557
noncomputable def c3540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c00c0330f0f0cfc
noncomputable def c3540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f233f43fd3ff43c3
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3540t⟩
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tl.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tr.values = true := by
  decide +kernel
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 14530399557
noncomputable def c3541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff033133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c3541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f3cfccff03c83f233f43fd3ff43c3
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3541t⟩
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tl.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tr.values = true := by
  decide +kernel
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 15106399557
noncomputable def c3542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c03f0f0f3cfc
noncomputable def c3542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f233f43fd3ff43f3
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3542t⟩
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  decide +kernel
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 15170399557
noncomputable def c3543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f20ff4ffd0fcc3f1fff00f1f3f0030f0f0cfc3ff0cfd
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3543t⟩
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  decide +kernel
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 15234399557
noncomputable def c3544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc83fd3ff43f303c4ffcfff0cfc00c3c3cf3f0cfd
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  decide +kernel
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 14085511577
noncomputable def c3545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc303cf0f30f000c3c3003c03f0
noncomputable def c3545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff1ffc7ffcf3f03fccff00f1
noncomputable def c3545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3545tll c3545tlr
noncomputable def c3545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce0c38f0efc38ff233cbcf20fcbff2
noncomputable def c3545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0f38fceff38cff
noncomputable def c3545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3545trl c3545trr
noncomputable def c3545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3545tl c3545tr
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3545t⟩
theorem c3545tll_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tll.values = true := by
  decide +kernel
theorem c3545tlr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tlr.values = true := by
  decide +kernel
theorem c3545tl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3545tll c3545tlr (by decide +kernel) c3545tll_closed c3545tlr_closed
theorem c3545trl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545trl.values = true := by
  decide +kernel
theorem c3545trr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545trr.values = true := by
  decide +kernel
theorem c3545tr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3545trl c3545trr (by decide +kernel) c3545trl_closed c3545trr_closed
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3545tl c3545tr (by decide +kernel) c3545tl_closed c3545tr_closed
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 14085599577
noncomputable def c3546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8cfdf3f00f1f3f40fcc3f303c00c3c30f0f0cfc
noncomputable def c3546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3ce3f38cce3fcbff2f33bfce
noncomputable def c3546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3546tl c3546tr
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3546t⟩
theorem c3546tl_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tl.values = true := by
  decide +kernel
theorem c3546tr_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tr.values = true := by
  decide +kernel
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3546tl c3546tr (by decide +kernel) c3546tl_closed c3546tr_closed
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 14155847577
noncomputable def c3547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff200c83f2cfcb0f133c7c3c00c303003c7cf1
noncomputable def c3547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce300fcce0f3b0cec0380ce333b3ce
noncomputable def c3547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3547tl c3547tr
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3547t⟩
theorem c3547tl_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tl.values = true := by
  decide +kernel
theorem c3547tr_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tr.values = true := by
  decide +kernel
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3547tl c3547tr (by decide +kernel) c3547tl_closed c3547tr_closed
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 14283847577
noncomputable def c3548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fccceffcb00ef33b3f2c0c83f2c3c4030f0f00f100c8ff2
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3548t⟩
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  decide +kernel
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 14347847577
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f100c3c3c03c4032
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc003c038ccef33b003
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 14603847577
noncomputable def c3550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fccce003b00ef338ff20fcb3f2c3c4030f0f00f100cbff2
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3550t⟩
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  decide +kernel
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 14859847577
noncomputable def c3551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fccceffcb00ef33b3f200c83f203c4030f0f3c31c3c4ff2
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3551t⟩
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  decide +kernel
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 14923847577
noncomputable def c3552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fcb0f100c3c3c03c4032
noncomputable def c3552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcceffcb00e3338c33
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3552t⟩
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tl.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tr.values = true := by
  decide +kernel
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 14987847577
noncomputable def c3553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffccec038cce30ccff20fcb3f2c3c4030f0f00f100cbff2
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3553t⟩
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  decide +kernel
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 15115847577
noncomputable def c3554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f100cb0fc00c3c3c03f00f1
noncomputable def c3554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fccce3fcbff2c03bcce
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3554t⟩
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tl.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tr.values = true := by
  decide +kernel
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 15243847577
noncomputable def c3555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fcb0f100c3c3c03c4032
noncomputable def c3555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fcccec0380cec33bcce
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3555t⟩
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tl.values = true := by
  decide +kernel
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tr.values = true := by
  decide +kernel
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 15307847577
noncomputable def c3556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0c3cf0f0032
noncomputable def c3556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff333bccec0380cec338c33
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3556t⟩
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  decide +kernel
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 14101511577
noncomputable def c3557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c433cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c3557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0c38cce3f340f20fc8fce
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3557t⟩
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tl.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tr.values = true := by
  decide +kernel
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 14101599577
noncomputable def c3558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc0cf3f3cf3f3cf0ffc033000c3c30fcc3c3c
noncomputable def c3558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fcf3f33fccce0f380f233f4ffd0fc8fce
noncomputable def c3558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3558tl c3558tr
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3558t⟩
theorem c3558tl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tl.values = true := by
  decide +kernel
theorem c3558tr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tr.values = true := by
  decide +kernel
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3558tl c3558tr (by decide +kernel) c3558tl_closed c3558tr_closed
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 14104671577
noncomputable def c3559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34c310cc4f31f3c3c3c00c3c30fcc3f3c
noncomputable def c3559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f33ff0ce3338c3fc03b30e3f340f20fc80ce
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tl.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tr.values = true := by
  decide +kernel
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 14171847577
noncomputable def c3560tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33cff0f0f33cfc0f0cff03c0f0fc3c333c0cf30303c0cc30000c0c03030cc0c3f0
noncomputable def c3560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc43ff10c3c7fffc003c43cf1fcff3fcfc30ff3f0fcffcf0c0fc333f0cffc
noncomputable def c3560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c3560tll c3560tlr
noncomputable def c3560trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33803ce3c3383f0e0c3383cce00c383ff20303803f2030c80f320cfc8330e
noncomputable def c3560trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff0f3fc30ff3c3fcfcff0cf0c33030fc0c300303f38ffce0f00c3fc3
noncomputable def c3560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3560trl c3560trr
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3560t⟩
theorem c3560tll_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tll.values = true := by
  decide +kernel
theorem c3560tlr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tlr.values = true := by
  decide +kernel
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c3560tll c3560tlr (by decide +kernel) c3560tll_closed c3560tlr_closed
theorem c3560trl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trl.values = true := by
  decide +kernel
theorem c3560trr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trr.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3560trl c3560trr (by decide +kernel) c3560trl_closed c3560trr_closed
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 14619847577
noncomputable def c3561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccff0c38cce300c0320fcbf3c00c3c3c03c400e
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3561t⟩
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  decide +kernel
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 14875847577
noncomputable def c3562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7cfc00c3c3cfcf3ffc
noncomputable def c3562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccf3333fccce00c83f20c38fce
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3562t⟩
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tl.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tr.values = true := by
  decide +kernel
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 15131847577
noncomputable def c3563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccff0c38cce30cc0f100cbf3c00c3c3c03f03f2
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3563t⟩
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  decide +kernel
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 15259847577
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc380320cc83f2f3f3ffc00c3c3cfcf00f1
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333fcc3333383ce3f38f33
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 15323847577
noncomputable def c3565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc80f13ff3ffc00cbf3c33f3c3c00c0c3c3cf3cfc
noncomputable def c3565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3fcc0ff33fcc333ccc3ce0338cce3f38cf3
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3565t⟩
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tl.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tr.values = true := by
  decide +kernel
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 14111055577
noncomputable def c3566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2333833f03f00f100c0cf0f0f03cd
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3566t⟩
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  decide +kernel
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 14111063577
noncomputable def c3567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf37ccd0f370cdc0340cd33370f100c40f1f3c0030f0c0cf0f0f000d
noncomputable def c3567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33ff33f30fc33f3cfccce3fcbff20fcbfcd03cb0f2cfcbcce
noncomputable def c3567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3567tl c3567tr
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3567t⟩
theorem c3567tl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tl.values = true := by
  decide +kernel
theorem c3567tr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tr.values = true := by
  decide +kernel
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3567tl c3567tr (by decide +kernel) c3567tl_closed c3567tr_closed
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 14111095577
noncomputable def c3568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fccce0f343f23f3bffcfcf3cfc3fc00300cc0cf0f0f00f1
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3568t⟩
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  decide +kernel
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 14111103577
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc7cfcf0f3f3cfff3cf03fc3f3000c3c3033c3ff0
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33f3f38c3f3cfc0f20fc83cd0c34ccd3f34cce
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 14111143577
noncomputable def c3570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7c3c00c0cf0f3c3c31
noncomputable def c3570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfccce3ff7ffd0fcbcce
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3570t⟩
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tl.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tr.values = true := by
  decide +kernel
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 14111151577
noncomputable def c3571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cce0cfc0f100c0cf0f0f03fd
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3571t⟩
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  decide +kernel
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 14111159577
noncomputable def c3572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cce0cfc0f100c0cf0f0f03fd
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3572t⟩
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  decide +kernel
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 14111175577
noncomputable def c3573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fccce0ff43f23f380f1f3f3ffc3fc003033c03f0f0f03f1
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3573t⟩
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  decide +kernel
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 14111183577
noncomputable def c3574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0cfccff33383fd0fc8fce03c7cfcfff0ff000c0cf0f0f03f1
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3574t⟩
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  decide +kernel
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 14111191577
noncomputable def c3575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3f383f2333833f03c7cfcfff0ff000c0cf0f0f03fd
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3575t⟩
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  decide +kernel
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 14117447577
noncomputable def c3576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f8cff03c4030f0f03f2
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3576t⟩
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  decide +kernel
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 14120711577
noncomputable def c3577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e33f80f100c3c3cf0c7c0d
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3577t⟩
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  decide +kernel
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 14120799577
noncomputable def c3578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8cfe03c4030f0f3c3d
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3578t⟩
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  decide +kernel
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 14187847577
noncomputable def c3579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f3c7c3203c4030c0c3c3c33c7c3e
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3579t⟩
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  decide +kernel
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 14315847577
noncomputable def c3580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fcb0f100c3c3c03c7032
noncomputable def c3580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffcfeffcbc3e33f8c03
noncomputable def c3580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3580tl c3580tr
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3580t⟩
theorem c3580tl_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tl.values = true := by
  decide +kernel
theorem c3580tr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tr.values = true := by
  decide +kernel
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3580tl c3580tr (by decide +kernel) c3580tl_closed c3580tr_closed
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 14379847577
noncomputable def c3581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f100c3c3c03c7c32
noncomputable def c3581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc003f0f8cfef3fb003
noncomputable def c3581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3581tl c3581tr
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3581t⟩
theorem c3581tl_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tl.values = true := by
  decide +kernel
theorem c3581tr_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tr.values = true := by
  decide +kernel
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3581tl c3581tr (by decide +kernel) c3581tl_closed c3581tr_closed
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 14507847577
noncomputable def c3582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0333fccfef0f80fef3fbc320fcbc3c00c0c3c03c4c3e
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3582t⟩
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  decide +kernel
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 14635847577
noncomputable def c3583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333ffc3e33fbcfef0c83f200c3c3c03c4c3e
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3583t⟩
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  decide +kernel
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 14891847577
noncomputable def c3584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3584t⟩
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  decide +kernel
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 14955847577
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc33f0c83f200c3c3c03c7c3e
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 15019847577
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc33f0c83f200c3c3c03c7c3e
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 15147847577
noncomputable def c3587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc330ff8cfef3f8ffe0fc80f1f0c8cfc00c3c3cf3f3c3e
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3587t⟩
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  decide +kernel
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 15275847577
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc33f0c83f200c3c3c03c7c3e
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 15339847577
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef3fbc33f0c83f200c3c3c03c7c3e
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 14127199577
noncomputable def c3590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c3590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ff8ffefff8cff
noncomputable def c3590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3590tl c3590tr
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3590t⟩
theorem c3590tl_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tl.values = true := by
  decide +kernel
theorem c3590tr_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tr.values = true := by
  decide +kernel
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3590tl c3590tr (by decide +kernel) c3590tl_closed c3590tr_closed
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 14133447577
noncomputable def c3591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f233f8ffe0ff3ffc00c3c3cf3f00f1
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3591t⟩
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  decide +kernel
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 14139847577
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe0ff8ffefff00f100c3c3cf3f03f2
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 14207047577
noncomputable def c3593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c3c03f3cfc
noncomputable def c3593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc8cfe0ff83c3
noncomputable def c3593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3593tl c3593tr
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3593t⟩
theorem c3593tl_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593tl.values = true := by
  decide +kernel
theorem c3593tr_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593tr.values = true := by
  decide +kernel
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3593tl c3593tr (by decide +kernel) c3593tl_closed c3593tr_closed
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 14335047577
noncomputable def c3594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0f0c3f2fff00f1f3f0030f0f0cfc3ff00fe
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3594t⟩
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  decide +kernel
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 14399047577
noncomputable def c3595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff3ffc03c4cfc00c0c3cf0f3cfc
noncomputable def c3595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c333f83fe3ff80ff
noncomputable def c3595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3595tl c3595tr
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3595t⟩
theorem c3595tl_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tl.values = true := by
  decide +kernel
theorem c3595tr_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tr.values = true := by
  decide +kernel
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3595tl c3595tr (by decide +kernel) c3595tl_closed c3595tr_closed
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 14527047577
noncomputable def c3596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c00c0330f0f0cfc
noncomputable def c3596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc8cfe0ff83c3
noncomputable def c3596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3596tl c3596tr
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3596t⟩
theorem c3596tl_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tl.values = true := by
  decide +kernel
theorem c3596tr_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tr.values = true := by
  decide +kernel
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3596tl c3596tr (by decide +kernel) c3596tl_closed c3596tr_closed
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 14655047577
noncomputable def c3597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffc03c433233f3cfc00c3c3cfcf0ffc
noncomputable def c3597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfc333fc3ff030ccc333f83fe3ff83c3
noncomputable def c3597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3597tl c3597tr
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3597t⟩
theorem c3597tl_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tl.values = true := by
  decide +kernel
theorem c3597tr_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tr.values = true := by
  decide +kernel
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3597tl c3597tr (by decide +kernel) c3597tl_closed c3597tr_closed
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 14719047577
noncomputable def c3598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff3ffc03c4cfc00c3c3cfcf3cfc
noncomputable def c3598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3030ff8ffe000c3c3
noncomputable def c3598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3598tl c3598tr
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3598t⟩
theorem c3598tl_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598tl.values = true := by
  decide +kernel
theorem c3598tr_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598tr.values = true := by
  decide +kernel
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3598tl c3598tr (by decide +kernel) c3598tl_closed c3598tr_closed
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 14847047577
noncomputable def c3599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3599t⟩
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  decide +kernel
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 14975047577
noncomputable def c3600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3600t⟩
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  decide +kernel
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 15039047577
noncomputable def c3601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3601t⟩
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  decide +kernel
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 15167047577
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c03f0f0f3cfc
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc8cfe0ff83f3
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 15231047577
noncomputable def c3603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0fcc3f1fff00f1f3f0030f0f0cfc3ff03f2
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3603t⟩
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  decide +kernel
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 15295047577
noncomputable def c3604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3604t⟩
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  decide +kernel
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 15359047577
noncomputable def c3605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3605t⟩
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  decide +kernel
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 14082247597
noncomputable def c3606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3f233fc030f0f00f1
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3606t⟩
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  decide +kernel
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 15365455277
noncomputable def c3607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c7c0dc3300f100c303003330f1
noncomputable def c3607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2003b3ce
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3607t⟩
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tl.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tr.values = true := by
  decide +kernel
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 15365455477
noncomputable def c3608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c7c0dc3f00f100c303003f30f1
noncomputable def c3608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2303b3ce
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3608t⟩
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tl.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tr.values = true := by
  decide +kernel
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 15435855217
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbc0d00c83f2c3c4cf100c303003c7cf1
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffce300ccff0f3b3ce00380cec338fce
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 15499855217
noncomputable def c3610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cbc0d00cbcf233c40f1c3c703100c3030f0c7cf1
noncomputable def c3610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff300cfceff3bc3f0f38ccef3380ce003b00ec33b3ce
noncomputable def c3610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3610tl c3610tr
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3610t⟩
theorem c3610tl_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tl.values = true := by
  decide +kernel
theorem c3610tr_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tr.values = true := by
  decide +kernel
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3610tl c3610tr (by decide +kernel) c3610tl_closed c3610tr_closed
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 15563855217
noncomputable def c3611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbc0d00cb032c3c4cf100c303003c7cf1
noncomputable def c3611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ceffc800e033b3ce
noncomputable def c3611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3611tl c3611tr
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3611t⟩
theorem c3611tl_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tl.values = true := by
  decide +kernel
theorem c3611tr_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tr.values = true := by
  decide +kernel
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3611tl c3611tr (by decide +kernel) c3611tl_closed c3611tr_closed
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 15627855217
noncomputable def c3612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff200c83f2cfc8cf1f3c40f100c3030c3c7c0d
noncomputable def c3612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc003c00cc03cf38fce033b0ce0f3bfce
noncomputable def c3612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3612tl c3612tr
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3612t⟩
theorem c3612tl_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tl.values = true := by
  decide +kernel
theorem c3612tr_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tr.values = true := by
  decide +kernel
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3612tl c3612tr (by decide +kernel) c3612tl_closed c3612tr_closed
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 15819855217
noncomputable def c3613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c037c0d00c8cf1f3c40f100c3030c3c400d
noncomputable def c3613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ceffc800e033b3ce
noncomputable def c3613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3613tl c3613tr
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3613t⟩
theorem c3613tl_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tl.values = true := by
  decide +kernel
theorem c3613tr_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tr.values = true := by
  decide +kernel
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3613tl c3613tr (by decide +kernel) c3613tl_closed c3613tr_closed
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 15883855217
noncomputable def c3614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbc0d00c83f2c3c4cf100c303003c7cf1
noncomputable def c3614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ce003b00e033b3ce
noncomputable def c3614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3614tl c3614tr
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3614t⟩
theorem c3614tl_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tl.values = true := by
  decide +kernel
theorem c3614tr_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tr.values = true := by
  decide +kernel
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3614tl c3614tr (by decide +kernel) c3614tl_closed c3614tr_closed
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 15947855217
noncomputable def c3615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f0340320fcb0f133c4c3100c303003c7cf1
noncomputable def c3615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300c03fc0ff3ce3f3b0ce00380ce0f3bfce
noncomputable def c3615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3615tl c3615tr
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3615t⟩
theorem c3615tl_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615tl.values = true := by
  decide +kernel
theorem c3615tr_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615tr.values = true := by
  decide +kernel
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3615tl c3615tr (by decide +kernel) c3615tl_closed c3615tr_closed
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 16139855217
noncomputable def c3616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f034032cfcb0f133c7c3100c303003c7cf1
noncomputable def c3616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce30cfcce0f3b0cec0380ce333b3ce
noncomputable def c3616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3616tl c3616tr
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3616t⟩
theorem c3616tl_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tl.values = true := by
  decide +kernel
theorem c3616tr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tr.values = true := by
  decide +kernel
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3616tl c3616tr (by decide +kernel) c3616tl_closed c3616tr_closed
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 16203855217
noncomputable def c3617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200cbc320fc8cf1f3c40f100c3030c3c7c0d
noncomputable def c3617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce30cfc330f3b3ce00380cec338fce
noncomputable def c3617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3617tl c3617tr
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3617t⟩
theorem c3617tl_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617tl.values = true := by
  decide +kernel
theorem c3617tr_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617tr.values = true := by
  decide +kernel
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3617tl c3617tr (by decide +kernel) c3617tl_closed c3617tr_closed
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 16267855217
noncomputable def c3618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbc0d00c83f2c3c4cf100c303003c7cf1
noncomputable def c3618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce30cfc330f3b3ce00380cec338fce
noncomputable def c3618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3618tl c3618tr
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3618t⟩
theorem c3618tl_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618tl.values = true := by
  decide +kernel
theorem c3618tr_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618tr.values = true := by
  decide +kernel
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3618tl c3618tr (by decide +kernel) c3618tl_closed c3618tr_closed
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
