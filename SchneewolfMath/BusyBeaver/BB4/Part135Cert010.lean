import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1324M : Machine 4 := unpackMachine4 2433835437
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f03f03fc3ff003c0cf000c3c30fcc3cf0
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0cc80f20ccc3cd03043c13334fcd
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 3713835437
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f20cccfcd0f04ccd0f34332
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 4993835437
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x380038905baa0001631d8a800058cc62a00016331558000180000000006016b5800018075560000602ab5800058c
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d8a800362daad6000d8b56ea800362d062a000d8b40000003201c556000d71018a80715cc01f601c67600000071b1d
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954428836) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc0e33ab20630000eac9d8c0003ab2c630000eacaab70003ab2000e38cd9b4000006438200011b24e096ec0003ab2
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc63001b315c18c006cc57763001b315c00c006cc57000119b307f155806c72faadc01b315d6ec006cc57
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14902403) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404432684589) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe361c6601c40018000), (unpackWindows 14 3 5 0x318c3b180630b76000c6315762a0c556ead56ec55755ac0038000), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954428836) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14902403) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404432684589) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 6273835437
noncomputable def c1327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ffc0307cfc3cf3f3c33f0ffc
noncomputable def c1327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1327tll c1327tlr
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c3f303cf0f3cfcfff20fc8ff20cc83cd3f37fcd03c8333
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1327t⟩
theorem c1327tll_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tll.values = true := by
  decide +kernel
theorem c1327tlr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tlr.values = true := by
  decide +kernel
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1327tll c1327tlr (by decide +kernel) c1327tll_closed c1327tlr_closed
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 8833835437
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f20cccfcd0304ccd0f34332
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 10113835437
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c33203c83330f34fcd03040cd3334032
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 11393835437
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c33203c83330f34fcd03040cd3334032
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 12673835437
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0330ccc33233343cd3f340f2
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 15233835437
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f20cccfcd0304ccd0f34332
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 17793835437
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c1fcf3c3c3cf3cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cccff2ffc833f33c833203c8fcdf3343cdff37cf2
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 21633835437
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cc80f20ccc3cd03043c13334fcd
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 22913835437
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f20cccfcd0304ccd0f34332
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 24193835437
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f20cccfcd0304ccd0f34332
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 25473835437
noncomputable def c1337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340c13334ffcfcf0cfcf3f3ffc
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1337tll c1337tlr
noncomputable def c1337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc0f23f37fcd0cc83f2
noncomputable def c1337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tll.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tlr.values = true := by
  decide +kernel
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337trl.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337trr.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 1157035457
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc04c3ccfc0ff03cf30f033c333000c303003c03f0
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3833303c8c0e0c3bfc10f343c13307cc13f04332
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 1173035457
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04c01f004f0100f0c3c00c0cf03fc0f3c
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330038c0e3c38332f307fc10f340f2
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 1176235457
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304c3c00c0cf03fc0f3c
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00cc0f200343cd0cc8c0e
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 1179435457
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cf007f0133c0ff000c0c303cc0c3c
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc00e3038f0e00c8332ff040cd0f340f2
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 1192235457
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8332ff043cd03c80c1f007f0130f003033c0ff03cf3cc1
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 1208235457
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04c3c00c0cf03fc0f3c
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf8332ff040cd0f340f2
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 1192235477
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e03cccf3f200cc80cf23c0fbf001003043f3c000c030f0fc3f003cd
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 1205035477
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f80f3300cc80cf23cfcbf0fc003043f3c000c030f03c3f003cd
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 1211435477
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf23cfc803cdffff000c100cc833fcfcff03f3c000c030f0fc3f03ffc
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff80f3303ff83ffe3fff833fe3cff8f0fe3ffcbf03efc3fbf3fe
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 1160235497
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf3730dc03430dc334f3c0304ff000c0cf030f000d
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30cccf33fccc03330cccce03c80ce3f3bc33
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 1163435497
noncomputable def c1348tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32013b2a01cb372aca8072cdc66aa01cb3700038003790000000006014a38000180d28e00006000038df2ca4
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xecd0e57aaa0000f924e099a5000050eab3400014399a500003826694000e474000006f91dd2940000e080000064382
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3617704655133) c1348tll c1348tlr
noncomputable def c1348trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x760e57aeaab2a01c59999aa8071666000e37c5998076006fd463b34000d4f99560003d46d558000f518eca8071666
noncomputable def c1348trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f201be32d95c80038cbd572000e32cecd0072babd558395eba80000df2483669401caeaeacd0072bab
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741087406826) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2941262330538) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf200e401bc0018000), (unpackWindows 12 3 5 0xab3476699aad5953b2baab195600ec6695a5280038000), c1348t⟩
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tll.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlr.values = true := by
  decide +kernel
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3617704655133) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trl.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trr.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741087406826) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2941262330538) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 1173035497
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8f3c03043cd3fc0c3c00c033033c033c
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0cc33333383ce3f3bf33
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 1176235497
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332030430d0f34c3c00c0cf03fc0f3c
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333338fce00cc333
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 1179435497
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34f3c03040cd33c0ff000c0c303cc0c3c
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf33338fce0cc80f20c3bc33
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 1208235497
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3333f8ffe0ccc33203043cd30f003033c0ff03cf00f2
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 1851237
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccb3323ccbffdcff4ffd0ccb0c1f3300c1c03003033c3cf033303fd
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 78651277
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304ccc00c0cf0f3c3ccc
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff32c03b3323ff7ffd0cc8f32
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 142651277
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00040c1c304c0c3330cf000c0c30f3c3ccc
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 206651277
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 270651277
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304ccc00c0cf0f3c3ccc
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff32c03b3323ff7ffd0cc8f32
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 398651277
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f3033c3cf00cc333000c303030c0f30
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf3300c13c33f0c33330c1
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f323ff7ffdf3f43fdcff7032
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3000c303030cf0ec03830ecc3bf0e
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 462651277
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdc3040fdc007ccc00040c1f033cf03033c3000c0c3033c0ccc
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccb00ecccbc320cc8f32c0cbffd00cb3fdf3f43fd3ff4c32
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 526651277
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 718651277
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf32fccb00ec0c8332cff4ffdfff7332
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 782651277
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1c304ccc00c0cf0f3c3ccc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc800ec03b3323ff7ffd0cc8f32
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 846651277
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e00ccf320ccb332fccbffdc0cb3fdf3f43fd3ff4c32
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 910651277
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4ccc00c0cf0f3c3ccc
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c03803330ccf32fff4332cccbf32
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 1102651277
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304ccc00c0cf0f3c3ccc
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff32c03b3323ff7ffd0cc8f32
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 1166651277
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4c0c3330cf000c0c30f3c3ccc
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cff3203cb0f20ccb3323ff7ffdc0c8f32
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 94651277
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03cc38003c0383fd0cc830e0304cf0333033000c3030ccc0cc1
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 286651277
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70c10ff73fd3333ccc00c0cf0f3c00c1
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300ff320ccb3323ccb00e
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 414651277
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c103f7cccf030ccc030400cc030cf000c0c30f3c0c0c
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00ff32ccc8f32c038032c0c8ffd0ff73fdfff4332
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 478651277
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3dc307ccc030403df033cf03033c3000c0c3033c0ccc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c038c033cc8332cccbf32fff73fd3ff7cfdc3f4cfd0ff7032
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 542651277
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcc03030cc0030430f0000c03030cc0c0300c
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330033003800030c00c033200ff40032300c8000e
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 926651277
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ccb00e30cc0c100c0cf033303fd
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 1054651277
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03043c13fc00cc00c00f033c0ccc
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf3803330cf30e003b00e0c3b0ce
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1118651277
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f70c1f3300c103f4c0cf030cf000c0c30f3c0ccc
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333ccbf32c03b0320cc8ffd0ff73fdfff7332
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 1182651277
noncomputable def c1375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0303cf0cf3c3300ccccc030f0000c33030cf0c330f0
noncomputable def c1375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4c0fd333f403fd0f3333cccccc3030cccc33000c1
noncomputable def c1375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1375tll c1375tlr
noncomputable def c1375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x338c00e33038c30e303c80cf2330c8033230cc8ccf2
noncomputable def c1375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cf0cc03330cccf303303338ccce0c0cc3c33
noncomputable def c1375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1375trl c1375trr
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1375t⟩
theorem c1375tll_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tll.values = true := by
  decide +kernel
theorem c1375tlr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tlr.values = true := by
  decide +kernel
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1375tll c1375tlr (by decide +kernel) c1375tll_closed c1375tlr_closed
theorem c1375trl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375trl.values = true := by
  decide +kernel
theorem c1375trr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375trr.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1375trl c1375trr (by decide +kernel) c1375trl_closed c1375trr_closed
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 110651277
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f4cc103070c1f304cccc030c0c33c0030c0c0c30f3c3ccc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330cf3e0cfb33efcfbf32ccc8f32c0c8ffdfff40320ccb03e
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 174651277
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307cccc0070c1f033cf03033c3000c0c3033c0ccc
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c033cc8332cccbf3230cbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 238651277
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cf32fccb03ec0c8332cff4ffdfff7332
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 302651277
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4ccc00c0cf0f3c3ccc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f8003c00cf32fff4332cccbf32
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 430651277
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040fd3333ccc030400cc030cf000c0c30f3c0c0c
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c03ccc8f32fcc8032c0c8ffd0ff73fdfff4332
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 494651277
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03070c100f4c0c3330cf000c0c30f3c3ccc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3323ccbf32fff70320ff73fd3ff4332
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 558651277
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4ccc00c0cf0f3c3ccc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8f32fff4332cccbf32
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 750651277
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c33ccc8f32fccbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 814651277
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40c1c3043fd3333ccc00c0cf0f3c3c01
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3ef0f8c333ccbf32fff4332cccb03e
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 878651277
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30ccf320ccb332fccbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 942651277
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4ccc00c0cf0f3c3ccc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30ccf32fff4332cccbf32
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 1070651277
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ccc03070c103330cc00c0cf0f3c0ccc
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fcc803ec0fb3323ff7ffd0cc8f32
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 1134651277
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf32fccb03ec0c8332cff4ffdfff7332
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 446651277
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3040fdf333f0c33300c1cc30c0c0c30cf000c0c30f3c0f0c
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c3cbf3203cb03ecccb0320cc8ffd0ff73fdfff4f32
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 510651277
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff4332c0f80c100c0cf0333033d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 574651277
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330f03e0cfb33e03043fd00c0cf03330332
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 1086651277
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30fcc0304ff000c0cf00fc0ccc
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fe0ccb03e03f83fe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 1150651277
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332c0f80c100c0cf033303fd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 1214651277
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff833203043fd333003033c0ff03f303f2
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 1281851297
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cf32fcc83323ff7ffdccc83fd03070c1333003033c3cf0f3333fd
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 2625851297
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00040c1c304c0c3330cf000c0c30f3c3ccc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 2753851297
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00040c1c304c0c3330cf000c0c30f3c3ccc
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 2945851297
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307ccc00070c1f033cf03033c3000c0c3033c0ccc
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03cf320ccb332fccbffd00cb3fdf3f43fd3ff7032
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 3393851297
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307ccc00070c1f033cf03033c3000c0c3033c0ccc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3cc8332cccbf32c0cbffd00cb3fdf3f43fd3ff4c32
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 3585851297
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00040c1c304c0c3330cf000c0c30f3c3ccc
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 3905851297
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cf32fccb00300c8332cff4ffdfff7332
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 3969851297
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00040c1c304c0c3330cf000c0c30f3c3ccc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3323ccbf3200cb032cff4ffdfff4332
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 4033851297
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cf32fccb00300c8332cff4ffdfff7332
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 4097851297
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cf32fcc800300c8332cff4ffdfff7332
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 4225851297
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fccc8f32fccbffd00cb3fdf3f43fd3ff4332
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 4353851297
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdc307ccc03040fdf033cf03033c3000c0c3033c0ccc
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03cf320ccb332fcc803230c8ffd0ff73fdfff7c32
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 4417851297
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdc3f70c103f43fdf330c0c3330cf000c0c30f3c00c1
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f300fc03c03cf32fcc833200cb032cccb003
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 4545851297
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cf32fccb03300c8332cff4ffdfff7332
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 4673851297
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cf320ccb332fccbffd00cb3fdf3f43fd3ff4c32
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 4737851297
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4c0c3330cf000c0c30f3c3ccc
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03ff32c0ccc330ccb3323ff7ffd00c8f32
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 4865851297
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cf32fccb03300c8332cff4ffdfff7332
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 4993851297
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3300c1c304c0cf030cf000c0c30f3c0ccc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ffcc8cf2f3c8332cccbffdcff4ffd00c8f32
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 5185851297
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304ccc00c0cf0f3c3ccc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ff32000f3323ff7ffd0cc8f32
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 5313851297
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cf32fcc800300c8332cff4ffdfff7332
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 5953851297
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cf32fcc803330c8332cff4ffdfff7332
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 6209851297
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304ccc00c0cf0f3c3ccc
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ff3200cf3323ff7ffd0cc8f32
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 7745851297
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040fd3333ccc0307cf03033c3000c0c3033c3c0c
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fccc8f32fcc8ffdfff43fd33f7cfdcff4332
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 7809851297
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307ccc00070c1f033cf03033c3000c0c3033c0ccc
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03cf320ccb332fccbffd00cb3fdf3f43fd3ff7032
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 7873851297
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fccc8f32fccbffd00cb3fdf3f43fd3ff4332
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 7937851297
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f3ccbf32000fffd0ccb3fdf3f43fd3ff7332
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 8065851297
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03c0fd0ff43323030ccc00c0c3033c00c1
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 8193851297
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c0c3330cf000c0c30f0c0c0c
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332c00cc3233f7cfd0ff7c32
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 8257851297
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0030ff4332300cccc0304cf000c0c3030300fd
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 8385851297
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040fd3333ccc0307cf03033c3000c0c3033c3c0c
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fccc8f32fcc8ffdfff43fd33f7cfdcff4332
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 8513851297
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fccc8f32fccbffd30cb3fdf3f43fd3ff4332
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 8577851297
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03f0333ccbf3230cfffd0ccb3fdf3f43fd3ff7332
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 8705851297
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03c0fd0ff43323030ccc00c0c3033c00c1
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 8833851297
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c0c3330cf000c0c30f0c0c0c
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcf2c0cc33233f7cfd0ff4cf2
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 8897851297
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3040fd3c30ccc3f30cf03fc033000c0c303cc0c0c
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33ccf3cfcf3330ccb033c3ccff3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 8965051297
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff43320038c0100c0cf033300c1
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 8981051297
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff43320038c0100c0cf033300c1
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 9000251297
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff433200f8c0100c0cf033300c1
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 9013051297
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04fcc3004ff000c00f033c0ccc
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c03e0f043fd0ccb00f
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 9016251297
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff433200f8c0100c0cf033300c1
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 10305851297
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3323ccbf3230cbc32cff4ffdfff4332
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 10433851297
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdc307ccc03040fdf033cf03033c3000c0c3033c0ccc
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03cf320ccb332fcc803230c8ffd0ff73fdfff7c32
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 10625851297
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c0c3330cf000c0c30f0c0c0c
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332c00cc3233f7cfd0ff7c32
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 11073851297
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3323ccbf3230cbc32cff4ffdfff4332
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 11137851297
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00ffccb03330cc332ccc8c323ff7ffdf0c8f32
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 11265851297
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3333ccc0307cf000c3c3033c3c0c
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332c0ccc320ff4ffdfff7c32
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 11713851297
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4c0c3330cf000c0c30f3c3ccc
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00f00ffccb003300c332ccc80323ff7ffdc0c8f32
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 11905851297
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c332000cc0333300c100c0cf000303fd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 12353851297
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00ffccb03330cc332ccc8c323ff7ffdf0c8f32
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 12545851297
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03043c13fc00cc00c00f033c0ccc
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3f30fc33c00f00ccc333ccf00f
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 14145851297
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf32fccb003fff43320ff73fd3ff7332
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 14273851297
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf32fccb00300c8332cff4ffdfff7332
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 14465851297
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040fd3333ccc0307cf03033c3000c0c3033c3c0c
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03fccc8f32fcc8ffdfff43fd33f7cfdcff4332
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 14913851297
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03fccc8f32fccbffd30cb3fdf3f43fd3ff4332
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 15105851297
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03070c1f3c0c0c00c0c3033c0ccc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf32fccb033fff43320ff73fd3ff7332
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 15365051297
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1c304ccc00c0cf0f3c3ccc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcc800ec03b3323ff7ffd0cc8f32
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 15400251297
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1c304ccc00c0cf0f3c3ccc
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcc803ec0fb3323ff7ffd0cc8f32
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 15413051297
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00ff40332300fb3001000c030f00c33000c1
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 15416251297
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cc00400c10c30430cc000c030f00f3c03ccc
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f00cf8c33e300fc03320f3073cc100ff4c03e
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 16705851297
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf32fccb00330c8332cff4ffdfff7332
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 16769851297
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307ccc00070c1f033cf03033c3000c0c3033c0ccc
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f03f3cc8332cccbf32c0cbffd00cb3fdf3f43fd3ff4c32
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 16833851297
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0fcf320ccb332fccbffd00cb3fdf3f43fd3ff4c32
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 16897851297
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcf32fcc800330c8332cff4ffdfff7332
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 17025851297
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03fccc8f32fccbffd30cb3fdf3f43fd3ff4332
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 17153851297
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ff3323ccbf3230cbc32cff4ffdfff4332
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 17217851297
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70c133f43fdf333c0c3330cf000c3c30f3c00c1
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f300fc03c0fcf32fcc833230cbc32cccb003
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 17345851297
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c13333cccc307cf03033c3000c0c3033c3c0c
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03fccc8f32fccbffd30cb3fdf3f43fd3ff4332
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 17473851297
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf32fccb03330c8332cff4ffdfff7332
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 17537851297
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c0fff32c0ccc330ccb3323ff7ffd30c8f32
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 17665851297
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03070c1f3c3c0c00c3c3033c0ccc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf32fccb03330c8332cff4ffdfff7332
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 17793851297
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fff3233cbcf20ccb3323ff7ffd30c8f32
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 18113851297
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4c0c3330cf000c0c30f3c3ccc
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03c0fcf32fccb003c0c83323ff7ffd00cb332
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 18753851297
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c0fcf32fccb033f0c83323ff7ffd30cb332
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 18945851297
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ccc03070c103330cc00c0cf0f3c0ccc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcc8c3300ff3323ff7ffd0cc8f32
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 20481851297
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0ff4332333003033c00c1
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 21765051297
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f303f000c00f033c0ff0
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3320f04fc10ff430e
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 21768251297
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff43320c380c100c0cf03330cc1
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 21781051297
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3320c3b03f0304cc100c0cf033303fd
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21797051297
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff43320cf80c100c0cf03330cc1
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 21800251297
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff43320cf80c100c0cf03330cc1
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 21813051297
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3304fcc0304ff000c00f033c0ccc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fc33e3f043fd0ccb03f
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 21816251297
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3320cfb03f0304cc100c0cf033303fd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 23105851297
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40c1c3043fdf030ccc00c0cf0f3c3ccc
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cbcf2c00cf32fff4332cccbf32
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 23233851297
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3300c1c304c0cf030cf000c0c30f3c0ccc
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03ffcc8cf2f3c8332cccbffdcff4ffd00c8f32
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 23425851297
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c0c3330cf000c0c30f0c0c0c
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf2c00c33233f7cfd0ff4cf2
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 23873851297
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fff3233cbcf20ccb3323ff7ffd30c8f32
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 23937851297
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40c1c3043fdf030ccc00c0cf0f3c3ccc
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cfc33fcc8cf20ccb3323ccbcf2
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 24065851297
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cb0330cc8ffdfff4cf20304cccf333cf000c0cf0f0303fd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 24385851297
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40c1c3043fdc030ccc00c0cf0f3c3ccc
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f000ccc3f30cf32fff4332cccbf32
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 24705851297
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f0cc80c3330cccc0304cf000c03300c303fd
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 24769851297
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff4332330c0c100c0cf0333033d
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 25345851297
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30fcc0304ff000c0cf00fc0ccc
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff30cc8cf30fcf03f
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 25409851297
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc33233cc0c100c0cf033303fd
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 206651377
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c300380320cc830e03f4ccc0304cf000c0c3030303fd
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
