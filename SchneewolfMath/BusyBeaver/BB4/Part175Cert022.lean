import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1321M : Machine 4 := unpackMachine4 229189297
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3730cd00f37f3f10cfc733f10c33400f10c0c7f031cc3c000303c0c030f0fc03300f1
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33e3fccb0f32f3ccbf032c00c8f03203ccbff32
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 293189297
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3703cd0c33733f1fcfc730cdc03c7f00c003c430f0000c0f030cc3c033f1
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc3fbc33e3c3f8000300cfbff320c0fbcf3203ccb0f323fccb033e
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 485189297
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c033e3c3f80f3200f37f0320c0f833f1fc0c400f1fc03000303c0c030f03c0c430cd
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 549189297
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c033e3c3f80f323c0cbf0320c0f830cd003c433f1fc03000303c0c030f0fc0c403cd
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 805189297
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd003c433f1fcfc7f00ccc0c430f0000c0f030cc3c3f031
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbc03300cfbc33e3c3f8ff32ffccbf032f0f34f03203cc8303e
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 869189297
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd003c433f1fcfc7f00c3c0c430f0000c0f030cc3c3f031
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbc03300cfbc33e3c3f8ff32ffccbf032f0f37303203cc8303e
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 933189297
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf37c3cdfcfc430cdcc337f00c003c430f0000c0f030cc3c033f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cff0fef00cf303300cfbc33e3fccbff320c0f8f0fe
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 7717189397
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f3c3f8000f0c0f803cd03cc8033e0cfc7f00c003c430f0000c0f0300c03030cd
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 165189497
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc33433f1fc0c400f1fcfc7f03cf00c430f0000c0f030cc3c0f031
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f8ff32ffccbf032f0f37303203cc8303e
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 229189497
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd00f37f3f1003c433f10c337f03ccc0c430f0000c0f030cc3c3f031
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f8ff32ffccbf032f00c8f03203cc8303e
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 293189497
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cd00f3703cd0c33733f1fcfc730cdc03c7f03c003c430f0000c0f030cc3c033f1
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000ff0030000cf0fefc3fb0003c0cf8303e00cf8ff32c3ccbcf32ffccbc33e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 421189497
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0030c0f803cd03cc8033e0cfc7f03c003c430f0000c0f0303c0f030cd
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 805189497
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03300cf8f0fe03cc803cdfc0c8303e0cfc7f031003c430f0000c0f030fc0f030cd
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 869189497
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03300cf8f0fe03cc803cdfc0c8303e0cfc7f031003c430f0000c0f030fc0f030cd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 933189497
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc0cc303e00f340f3200cf800f10cfc430f0000c0f030fc0f030cd
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1189189497
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbf03300cf80f320c0f8f0fe0c33400f10cfc430f0000c0f030fc0f003cd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 7717189597
noncomputable def c1337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0fcf00cfc0f3f00c3c0f0f0000c0f03000cc03cf0
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7f3fcffff000f1ffcf3f0fc0ccf3f33c0fcf3fcfc
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c1337tll c1337tlr
noncomputable def c1337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf80f320c0f8033e0cf340fcd0ffc430cd00f343fcd
noncomputable def c1337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe0fcf8f0fe3f3f8f0cf
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1337t⟩
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tll.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlr.values = true := by
  decide +kernel
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trl.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trr.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 101349297
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf37c3cdf03c430cdcc33730f0fc030f030000c300300c3c000f1
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef000c033ef0cf8f0fefcfc8303e3fccbff320cfcb303e
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 165349297
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032f0f34303200f3430cdcc33703cd003c7f00cc00c430f0000c0f030cc3c300f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33eccfcbff320cfcbcf3203ccb0f323fccbf3f2
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 229349297
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032c00c83032c0f3730cd00f37c3cdc03c7f00c003c430f0000c0f030cc3c030cd
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33eccfcbff320cfcbcf3203ccb0f323fccbf3f2
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 293349297
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccb0f32c0f3730cd00f37c3cdc03c7f00c003c430f0000c0f030cc3c030cd
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc3fbc33e3c3f8000300cfbf3f20c0f833f23fccbff32ccfcb033e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 485349297
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c033e3c3f833f2fc0c80f320c0f830cdfc0c400f1fc03000303c0c030f03c0c403cd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 549349297
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00300cf8f0fe0cfcbf03203cc8303e00f3400f10c33430f0000c0f030fc030f032
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 805349297
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f34f0320c33730cd00f37f00ccc0c430f0000c0f030cc3c000f1
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef00cc033ef0cf8f0fe0cfcbf3f203cc8ff32ffcc8303e
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 869349297
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c8f032cc33403cdf0f37f00c003c430f0000c0f030cc3c030cd
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef00cc033ef0cf8f0fe0cfcbf3f203cc8ff32ffcc8303e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 933349297
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8ff32cc33403cdf0f37f00c003c430f0000c0f030cc3c030cd
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cff0fef00cf303300cfbc33e0cfcbf3f20c0f8f0fe
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 7717349397
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f3c3f8000f0c0f80f320cfc8033e0c337f00c003c430f0000c0f0300c03003cd
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 165349497
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3730320c33730cd00f37f03cf00c430f0000c0f030cc3c000f1
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f833f2fcfc8ff32fc0c80f32ffcc8303e
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 229349497
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cb3032cc33403cdf0f37f03c003c430f0000c0f030cc3c030cd
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbf00300cfbc33e3c3f833f2fcfc8ff32fc0c80f32ffcc8303e
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 293349497
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3203ccb0f32c0f3730cd00f37c3cdc03c7f03c003c430f0000c0f030cc3c030cd
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000ff0030000cf0fefc3fb0003c0cf8303e00cfb33f2ffcc833f2fcfcbc33e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 421349497
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0030c0f80f320cfc8033e0c337f03c003c430f0000c0f0303c0f003cd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 805349497
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03300cf8f0fe0cfcbf03203cc8303e0c337f031003c430f0000c0f030fc0f003cd
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 869349497
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0330c0f80f320cfc8033e00f3400f10c33430f0000c0f030fc0f3f032
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 933349497
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc0cc303e03cc833f200cf800f10c33430f0000c0f030fc0f003cd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1189349497
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbf03300cf833f20c0f8f0fe00f3400f10c33430f0000c0f030fc0f00f32
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 7717349597
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0fcf00cfc0f3f00c3c0f0f0000c0f03000cc03cf0
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7f3fcffff000f1ffcf3f0fc0ccf3f33c0fcf3fcfc
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c1356tll c1356tlr
noncomputable def c1356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf83ff20c0f8033e0ff340f3200f3433cd03f3433f2
noncomputable def c1356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe0fcf8f0fe3f3f8f0cf
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 101509257
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf33ff0c0330cc33c3cf000c3030f0c0ff0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c400d03c70f133c40cd
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8f32fcc8c3e30c8332ff34032c0cb332
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cc03ccf8f3efcfbc03
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 101509277
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccffc300c3030cf0f3c0c3000c3030f0c0ff0
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370cd3337ccd33c7cf13f300f1c3c40cd
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e00fb03e30fb3323ccb032ff340320ccbf32
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0cc03330fcc3c3f83fe3cfbf3e03fb3fe
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 101509457
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc303cf0c0cf000c303030c3cf0
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd33c7cf130c40f1c3c4c0d
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8f32fcc803ef0c8332cf34fcdff37332
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc33cfbf3ef0f833eccfbc03
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 101509477
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f3ff0c0f3c3c33c3cf000c3030f0c0ff0
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd33c7cf1fff00f1c3c4ccd
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf8c3ef0f833eccc8f3230cbc320ccbf32
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc33ffbffefcf8cfef3fbc03
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 101509597
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cf8cc30cc8ccd0f34c3ecff303cc3f0cf000c3c303fc00f1
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 165509217
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccdc0370cdf3340f1ffc3031f3c0030f0c0cf03fc30f1
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0fc033cfbf3e330c33efcc8c3eccc8c32f0c83323ccb33e
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 229509237
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030ff0ffc000cf0c0cf000c303030c3cf0
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf1cf30fccc330ccc0f300f1
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fb3323ccbf323f37fcdf3343cdcf34332
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fcfb0fe0cfb33e3cfb3fe
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 229509257
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ff03030ccc33c3cf000c0c30f0c0ff0
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03c70f1c034ccd
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf32c0f8c3e0ccb332c0c8c32f0c8f32
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3cff8c033cfbf3ec3fbc03
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 229509277
noncomputable def c1365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc3ff03030cf000c0c30f0c3cf0
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f10334ccd
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1365tll c1365tlr
noncomputable def c1365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ec0f8c3e0cf8f32c0c8332cccbf32
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0cc03fcfb0fecff8cc3
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tll.values = true := by
  decide +kernel
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trl.values = true := by
  decide +kernel
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 229509297
noncomputable def c1366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd003c700f10c33730f0000c0f0300c3c3300c
noncomputable def c1366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc80f32c3ccb0032c0f34c3cdf0f34c032
noncomputable def c1366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1366tll c1366tlr
noncomputable def c1366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33e00cfb033e30cfbff320fccb3f323fcc8303e
noncomputable def c1366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0f3003f03f8c0030c00c33c3
noncomputable def c1366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1366trl c1366trr
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1366t⟩
theorem c1366tll_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tll.values = true := by
  decide +kernel
theorem c1366tlr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tlr.values = true := by
  decide +kernel
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1366tll c1366tlr (by decide +kernel) c1366tll_closed c1366tlr_closed
theorem c1366trl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366trl.values = true := by
  decide +kernel
theorem c1366trr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366trr.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1366trl c1366trr (by decide +kernel) c1366trl_closed c1366trr_closed
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 229509337
noncomputable def c1367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff00030cf0f3c0ff0f0c0f3000c303030c3f30
noncomputable def c1367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103340f1c3c4cf13c30ccc303030ccc30fcc
noncomputable def c1367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1367tll c1367tlr
noncomputable def c1367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32c0f8332ccc8f32cf34fcd3337ccd0f37fcd
noncomputable def c1367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f3fe330fcc33cfbf3ef0f833eccfb0fe
noncomputable def c1367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1367trl c1367trr
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tll_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tll.values = true := by
  decide +kernel
theorem c1367tlr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tlr.values = true := by
  decide +kernel
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1367tll c1367tlr (by decide +kernel) c1367tll_closed c1367tlr_closed
theorem c1367trl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367trl.values = true := by
  decide +kernel
theorem c1367trr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367trr.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1367trl c1367trr (by decide +kernel) c1367trl_closed c1367trr_closed
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 229509357
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4c00df003730f0000c0f0300c3c3300c
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c83032cc0c8c03200f34c3cdf0f37c032
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1368tll c1368tlr
noncomputable def c1368trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8303e00cf8ff3203cc83f32cfccbff32
noncomputable def c1368trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0c33c33cf0cf003303fbc0fecc00ff003
noncomputable def c1368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1368trl c1368trr
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368trl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trl.values = true := by
  decide +kernel
theorem c1368trr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trr.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1368trl c1368trr (by decide +kernel) c1368trl_closed c1368trr_closed
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 229509377
noncomputable def c1369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc3ff03030cf000c0c30f0c3cf0
noncomputable def c1369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd03c70f10334ccd
noncomputable def c1369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1369tll c1369tlr
noncomputable def c1369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00fb03e30f8f32ff34332cccbf32
noncomputable def c1369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe3cfbf3ec3f8cc3
noncomputable def c1369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1369trl c1369trr
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tll_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tll.values = true := by
  decide +kernel
theorem c1369tlr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tlr.values = true := by
  decide +kernel
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1369tll c1369tlr (by decide +kernel) c1369tll_closed c1369tlr_closed
theorem c1369trl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369trl.values = true := by
  decide +kernel
theorem c1369trr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369trr.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1369trl c1369trr (by decide +kernel) c1369trl_closed c1369trr_closed
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 229509437
noncomputable def c1370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f1f3f0ffcfff30f1
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1370tll c1370tlr
noncomputable def c1370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3ccbf32c0f8332cf34fcdff37332
noncomputable def c1370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0f0feccf8f3efcfb3fe
noncomputable def c1370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1370trl c1370trr
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1370t⟩
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tll.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tlr.values = true := by
  decide +kernel
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370trl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trl.values = true := by
  decide +kernel
theorem c1370trr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trr.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1370trl c1370trr (by decide +kernel) c1370trl_closed c1370trr_closed
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 229509457
noncomputable def c1371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff030f0cfc33c3cf000c0c30f0c0ff0
noncomputable def c1371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03c70f1f034ccd
noncomputable def c1371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1371tll c1371tlr
noncomputable def c1371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb03e30fbc3eccc8f32c0cbc320ccbf32
noncomputable def c1371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3cff8c033cfbf3ec3fbc03
noncomputable def c1371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1371trl c1371trr
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371tll_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tll.values = true := by
  decide +kernel
theorem c1371tlr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tlr.values = true := by
  decide +kernel
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1371tll c1371tlr (by decide +kernel) c1371tll_closed c1371tlr_closed
theorem c1371trl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trl.values = true := by
  decide +kernel
theorem c1371trr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trr.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1371trl c1371trr (by decide +kernel) c1371trl_closed c1371trr_closed
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 229509477
noncomputable def c1372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdfff00f1c3c4ccd
noncomputable def c1372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1372tll c1372tlr
noncomputable def c1372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e3ccbf32f0c8332cccb03e
noncomputable def c1372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fff8c03c3fbcfecffbc03
noncomputable def c1372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1372trl c1372trr
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1372t⟩
theorem c1372tll_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tll.values = true := by
  decide +kernel
theorem c1372tlr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tlr.values = true := by
  decide +kernel
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1372tll c1372tlr (by decide +kernel) c1372tll_closed c1372tlr_closed
theorem c1372trl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trl.values = true := by
  decide +kernel
theorem c1372trr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trr.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1372trl c1372trr (by decide +kernel) c1372trl_closed c1372trr_closed
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 229509497
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00c80f32f0f3403cd30f34c0320c337303c003c430f0000c0f030cc3c330cd
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0ff3c33c00fc0fecc00c33c3f0cf8033e30cfbff32cfcc8ff320c0f8c0fe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 229509537
noncomputable def c1374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f0c3c3fc3ff0f0f3cf00fc3c3000c0c3033c33f0
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40cd0fc73f13fc7ffc03c73fcf3f03fc3ff30f1
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1374tll c1374tlr
noncomputable def c1374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cfbf32ccc8f32c0f8fcdff343cd3337ccdcf34332
noncomputable def c1374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fff8cc3f30fcfecffb0fe3cfbf3e33f8ffe
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tll.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tlr.values = true := by
  decide +kernel
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trl.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trr.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 229509557
noncomputable def c1375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd03c70f10334ccd
noncomputable def c1375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1375tll c1375tlr
noncomputable def c1375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfb03e30f8f32ff34332cccbf32
noncomputable def c1375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe3cfbf3ec3f8cc3
noncomputable def c1375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1375trl c1375trr
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1375t⟩
theorem c1375tll_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tll.values = true := by
  decide +kernel
theorem c1375tlr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tlr.values = true := by
  decide +kernel
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1375tll c1375tlr (by decide +kernel) c1375tll_closed c1375tlr_closed
theorem c1375trl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trl.values = true := by
  decide +kernel
theorem c1375trr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trr.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1375trl c1375trr (by decide +kernel) c1375trl_closed c1375trr_closed
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 229509577
noncomputable def c1376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f10334ccd
noncomputable def c1376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1376tll c1376tlr
noncomputable def c1376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30f833eccfbf320ccb3323ccb03e
noncomputable def c1376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0f3fe03fb0fe0ff8cc3
noncomputable def c1376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1376trl c1376trr
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tll_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tll.values = true := by
  decide +kernel
theorem c1376tlr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tlr.values = true := by
  decide +kernel
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1376tll c1376tlr (by decide +kernel) c1376tll_closed c1376tlr_closed
theorem c1376trl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376trl.values = true := by
  decide +kernel
theorem c1376trr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376trr.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1376trl c1376trr (by decide +kernel) c1376trl_closed c1376trr_closed
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 2853509217
noncomputable def c1377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c1377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff34032c0cb3cd3337ccd0f34fcd
noncomputable def c1377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1377tll c1377tlr
noncomputable def c1377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf8f3efcf8c3eccc8f32fcc833e
noncomputable def c1377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfff0f00fc33fcc3300fc03330cfc3
noncomputable def c1377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1377trl c1377trr
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377tll_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tll.values = true := by
  decide +kernel
theorem c1377tlr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tlr.values = true := by
  decide +kernel
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1377tll c1377tlr (by decide +kernel) c1377tll_closed c1377tlr_closed
theorem c1377trl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377trl.values = true := by
  decide +kernel
theorem c1377trr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377trr.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1377trl c1377trr (by decide +kernel) c1377trl_closed c1377trr_closed
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 4133509217
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33700f10033700cd0c3c330f0000c030303c0c000f1
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3233cc8c332f0cc80f32c00c80332c0f34c3cdf0f370332
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33e0000c033ec0cf8c33effccb003e0fccb3f323fcc8303e
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf3c3fcf0cc00fcc30c33c33000c30030c30f33c3
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 7973509217
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd3fc3ff003c7f3033c3c3000c0c303cc3cf0
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cfc3c03f30f0cf8f3e3f3433230f8cc3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 15653509217
noncomputable def c1380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c1380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32cf34fcdff37ccd03370cd33343cd
noncomputable def c1380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1380tll c1380tlr
noncomputable def c1380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e00fb03eccc8f32fcc8c3e
noncomputable def c1380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffff0f03fc3ffcc3c00fc03330cfc3
noncomputable def c1380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1380trl c1380trr
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tll_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tll.values = true := by
  decide +kernel
theorem c1380tlr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tlr.values = true := by
  decide +kernel
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1380tll c1380tlr (by decide +kernel) c1380tll_closed c1380tlr_closed
theorem c1380trl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trl.values = true := by
  decide +kernel
theorem c1380trr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trr.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1380trl c1380trr (by decide +kernel) c1380trl_closed c1380trr_closed
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 16933509217
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc83f3200f34c3cdf0f3400f10c33430f0000c0f030cc3c330cd
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff0cf0cf3c3fcf0c033e30cf8303e3fccbff32cc0fbc33e
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 20773509217
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff330cc3e0cf8fc30f340f13334cf000c3c303fc0332
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 421509257
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c3c30c0cf03030cf3c0ff000c3c3033c3ff0
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373f1c0370cd03c70f1f333fccc0c43f1
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3230f8332ccc8f32ff34c320f373cd3f37c32
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc333f8ffeccf8f3efcfbc03
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 421509297
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc030cfcc0cf000c3c300cc3cf0
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3330c3c330f833e0f34fcd0cc8f3e
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 421509357
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3400d33340310c30f0c03c400c3fc3ff033c0030f0c3f30f3c0c0c
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3f30cfc3fc0fc033c0ccc33cf8c3e0cf833200c8c323cc8c03
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 421509397
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff00c30cf000c3c30fcc3cf0
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf8003330cc3e0f34fcd0cc833e
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 421509457
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf034cf13fc7c31f3f3ffc03c7c3cffc0c3cf3c0030f0c0cf03fc033c
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0fc03330fcfe3cfbf3efffbc3e0cc8c3eff37ccd0f34fcdf0c833e
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 421509597
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf80c3330cc3e0f34fcd0cc833e
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 4453509217
noncomputable def c1389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3703cd3033430cdcc33730f0003c4f030000c330300c3c300f1
noncomputable def c1389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c803f233cc83f32cfccb333203cc8c032000cb00320cccb0f32
noncomputable def c1389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1389tll c1389tlr
noncomputable def c1389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf0cf3c3cc00cf0c30cf0f033e30cf8303e30fc8c03e00cf83003
noncomputable def c1389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf33c3c3f0fcfc3f330f03c3f300fc003cc00f0cc3f0f0f
noncomputable def c1389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1389trl c1389trr
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1389t⟩
theorem c1389tll_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tll.values = true := by
  decide +kernel
theorem c1389tlr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tlr.values = true := by
  decide +kernel
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1389tll c1389tlr (by decide +kernel) c1389tll_closed c1389tlr_closed
theorem c1389trl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trl.values = true := by
  decide +kernel
theorem c1389trr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trr.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1389trl c1389trr (by decide +kernel) c1389trl_closed c1389trr_closed
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8293509217
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc33f0c33e3f3433230f8f3e
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 22373509217
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c33e3f3433230f8f3e
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 741509257
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd03c70f1c034ccd
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8f32fcc8332ff34c32f0cb332
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33ccf8f3efcf8cf3
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 741509277
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370f13f33fcc03c40cd
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf32c0f8c3e0ccb3323f37fcdc0c8f32
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 741509457
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337c31f3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcff3e0cf8f3ef0cc33230fbfcd0f34fcdf0cbc3e
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 741509477
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340f1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfffefcfbcfef0cfc3e0cf8332ff37c3230f8f3e
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 805509217
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc00f1f037cf000c3c3033c0ff0
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cf8f3e33cc3320f34fcdff34c3e
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 869509237
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1cf33fccc333ccc0f300f1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8f32fcc8c3eff343320f373cd3f37332
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfcfeccf8f3efcfbffe
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 869509257
noncomputable def c1398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f1c034ccd
noncomputable def c1398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1398tll c1398tlr
noncomputable def c1398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33efcc8c3ef0fb33230cbc320cc8f32
noncomputable def c1398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfffe3cfbf3ef3fbc33
noncomputable def c1398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1398trl c1398trr
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1398t⟩
theorem c1398tll_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tll.values = true := by
  decide +kernel
theorem c1398tlr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tlr.values = true := by
  decide +kernel
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1398tll c1398tlr (by decide +kernel) c1398tll_closed c1398tlr_closed
theorem c1398trl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trl.values = true := by
  decide +kernel
theorem c1398trr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trr.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1398trl c1398trr (by decide +kernel) c1398trl_closed c1398trr_closed
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 869509277
noncomputable def c1399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdff300f1c3c4ccd
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1399tll c1399tlr
noncomputable def c1399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e3ccbf32f0c8332cccb03e
noncomputable def c1399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c33c3fbcfecffbc33
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tll.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tlr.values = true := by
  decide +kernel
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trl.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trr.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 869509297
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cbf032cc33403cdf0f37f00c003c430f0000c0f030cc3c030cd
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcff3f3f00ccf033fc0cfc33e3c3f8303e3fccbff3200cfbf0fe
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 869509337
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f333fcc3c30c0cf033f0cffc3cf03fc3f3000c3c3033c000c
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0f833230f8fcdf3343cdff3433e
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 869509357
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df037fccf033f0cf3300f1
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbfcd0cc83cd0334ccdf334fcd
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ef0f833e3cfbcfe
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 869509377
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf333fcc03c4ff0ffc0cf000c3c30f3c3c0c
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbc3e0cf83323f37fcd30f8f3e
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 869509437
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbc3e0cf83323f37fcd30f8f3e
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
