import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1328M : Machine 4 := unpackMachine4 10294341437
noncomputable def c1328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c31f3f03fc3ff3f31
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1328tll c1328tlr
noncomputable def c1328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23ff7ffdfcf4cfdf3f7c32
noncomputable def c1328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff3f8ffe3cfbf3e33fbffe
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tll.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tlr.values = true := by
  decide +kernel
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trl.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trr.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 23094341437
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c31f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8cfd0fc7c3df3f4cfe
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 2614197437
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f730fd303f7c031003c7c0fd003f0f3f00c0f033f0000c0f030ccfc0c031
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cf3cf3cf00ff03fb300f0cf3f30320c0f83ffd33ff7cffdcfff4c0fe
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 15412597437
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30fbc3ef3f40f133f7c02f3f00fc33f0c3c00c3c30f0f3c31
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 15414197437
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f8cfef3fbcfdf0c40f133f7c32
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 24499317437
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffc3f0f0cc3f03fc3fd03f4cfd03f0030f0c0c3c03c4c3e
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 25139317437
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff40f133f4c3c00c3c3003f0c3e
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 51349437
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33f83fe3ffbcfd03c43f133f4c3e
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1331357437
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfd30f80fc00c3c3030f00f1
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 3187357437
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c3030f0cc3e33f43fd3ff4f3e
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 3891357437
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e601c6ac0f338071ab09cce01c6ac0007c6b19a4001e000269000780719a4000001c6ac00000e297947ce60000e30000000979403e6000060000000001803cce0000602733800018099e60000e300005629794
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2679c6b13d499e601c4f51f3980713d49ccf58d67100f98e359c43ccf58d67100f9d6359c43cce38d671273380039c403e6000e7100f9c6b1ab03ccf1ac6ac2733c6b1ab03cce000e7127338e359c4
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74128048) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7cd8000e2b800600038ae99d8000e2b8007d6355cd001e000d7340078e355cd000a000123a679d63559d99e638d5675f398e3559d99e6000d6740000003281000038d4a0400056352817ce6000d675f39d63559d
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf9c6ab64f3ccf1aad93e733c6ab64f9cce01ad93c00046ab63f3cce01ad93c0f9806b64f000b1ac5359f3656358ae000a01c535800656358ae99d838d62b9f360e358ae99d958d62b8000006b63f
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625512110) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145812943828) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a8e358d6201c40018000), (unpackWindows 7 3 5 0xf9cc0f9ccf3001f399cf338000), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74128048) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625512110) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145812943828) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 7731357437
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e33f40fc03c4ffd30f3cf0ffc033000c3c30fcc0f3c
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 9011517437
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f313fcc7c0fc03cc43f31cc0f000fc000c0f0300c0f0c0fc
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c303e00f3cc3cf0cf08f3c2003c430fdcc3f7f3c2
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 9012797437
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e003c30f3308fc23ff4c023c08c3e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 9013597437
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d03f033103c7ff030f3f3000c3c30f3c0f3c
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccf30f8f3e3ff4cf23fcbc0f
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 9014397437
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f3ccfd33c8ff203f033100c3c3030f00f1
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 10291517437
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fc3cf3f3c33f0c3c0fc3ff003c0030f0c3f30f3c3c3c
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ccfe3cfbf3e3ff8c3efff4302f3f40f10fc4cfd3ff433e
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 10291677437
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf33f8f3efcf8ffe30fbffd0c0bcfd0fc4cfd3ff433e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 10291837437
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfcfcf00fc33f03fc
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0f0803e30f8302f3f4ffdfff40c2
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c3fefcf80fe33f8ffe
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 10292317437
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3ff40f133f43023cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 10292637437
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf800233f4ffd0c080fc30f0f3cf3c0030f0c3f30ffc00f1
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 10293277437
noncomputable def c1349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1349tll c1349tlr
noncomputable def c1349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc8c3ef0f8ffd3fc4cfdf3f7ffd
noncomputable def c1349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1349trl c1349trr
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tll_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tll.values = true := by
  decide +kernel
theorem c1349tlr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tlr.values = true := by
  decide +kernel
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1349tll c1349tlr (by decide +kernel) c1349tll_closed c1349tlr_closed
theorem c1349trl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trl.values = true := by
  decide +kernel
theorem c1349trr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trr.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1349trl c1349trr (by decide +kernel) c1349trl_closed c1349trr_closed
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 10293437437
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1350tll c1350tlr
noncomputable def c1350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3fc8c3ef0f8332f3f4ffdfff4cf2
noncomputable def c1350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trl.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trr.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 10293917437
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf33f8f3efcf8ffe30fbffd0ccbcfd0fc4cfd3ff433e
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 10294077437
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3ff40f133f43323cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 10294237437
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cf80f233f4ffd0cc83f2
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 14131357437
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30f8cfdf3f43fff3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 15411357437
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfd30f80fc00c3c3030f00f1
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 16691357437
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffcc3e03c4cfdf3f4cfe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 18419357437
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40fc00c3c3030f00f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 18483357437
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc03c7c3c00c3c3030f00fc
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc3ef00ccff
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 19123357437
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3fbc33f3f4c3e33fbc3f
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 20531357437
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffe0ffcffff3f4c3e03c43f133f4cfe
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 21811357437
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6000e2b271a80038ac000035dde500003577794001e0002691f38800038c8d620000e32b13800018000000000602713800018003e600006000000009794
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2358adabab4001e01ae771f38806bab48d6201aead1f38adabab403e6d5b62b271ab56d8ac03e635b62b271a8d6d8acac6a35b62b2b1ab56d8ac
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051053740) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23588d6d5d57ce2d5b57540078d6d5cd001ed5b5735f388d6d5d57ce2000d676358800359d0000000ca040000d6d2810000d5b4a0400780035cd
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x271aadab6c7ac6ab6adb1e71a806b6c7ac6a01adb1c0f9adab6c7000001adafc0002dab6bf000a0001238002806bbb6000ab6aeed80f9806b6c7
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428994246101) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2061154780) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x158d671a81f38d62f9c40078000), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051053740) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428994246101) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2061154780) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 23091517437
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0f083fe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 23091837437
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffc0fe33f83c233f7cfd30f83fe
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 23091997437
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f80ff03f00f100c3c3030f0cfd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 23092317437
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3e3cf8ffd03c4cfd0f08f3cffc0c3cfcc0030f0c0330f3c00fc
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 23092637437
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e3cf830233f4ffd00083c2
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 23093117437
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 23093277437
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffd0fc8c3e03f00f100c3c3030f0cfd
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 23093437437
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 23093597437
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cff0ffccfe0ff83f233f7cfd30f8ffe
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 23093917437
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 23094077437
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 23094237437
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f230f80fc00c3c3030f00f1
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1075861457
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230f83cd30340cdcf370f1c0c40f1c3f003033c00fc00c400d
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 565461457
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d30c8c3ec0c40f100c00fcc3f30f1
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 1205461457
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e33f8ccdc034c0d30c80f100c70310ff003003f30fccff30f1
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 435869457
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3ef0fbc0df3c4c0dc00b0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 755869457
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003f03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8fcdff37002f3343cd03370cd33373cd
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 1075869457
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f37fcdc0083cd3034ccdf3373cd
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 564669457
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd03c43f13034ff003f0cf000c00f00fc03fc
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe300ccfe0ffb3fe30f80fec00803ec0fb0fe
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 1204669457
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f340f10fc4c0d3fc00fc00c0cf00fc03fc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3fecff8ffe03fb0fec00b03e30f8cfe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 565469457
noncomputable def c1382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1382tll c1382tlr
noncomputable def c1382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbfcdc0c803e0f373cd3034ccdf334fcd
noncomputable def c1382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1382trl c1382trr
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tll_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tll.values = true := by
  decide +kernel
theorem c1382tlr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tlr.values = true := by
  decide +kernel
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1382tll c1382tlr (by decide +kernel) c1382tll_closed c1382tlr_closed
theorem c1382trl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382trl.values = true := by
  decide +kernel
theorem c1382trr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382trr.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1382trl c1382trr (by decide +kernel) c1382trl_closed c1382trr_closed
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 757469457
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f37fcdc0c83cd3034ccdf3373cd
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 1141469457
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8fcdff37032f3343cd03370cd33373cd
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 1205469457
noncomputable def c1385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc3fc3ff003f03f000c0cf0f3c33f0
noncomputable def c1385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1385tll c1385tlr
noncomputable def c1385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff37032c0fb3cd3337ccd0f34fcd
noncomputable def c1385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefff83fec3f8cfef3fb3fe
noncomputable def c1385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1385trl c1385trr
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1385t⟩
theorem c1385tll_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tll.values = true := by
  decide +kernel
theorem c1385tlr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tlr.values = true := by
  decide +kernel
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1385tll c1385tlr (by decide +kernel) c1385tll_closed c1385tlr_closed
theorem c1385trl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trl.values = true := by
  decide +kernel
theorem c1385trr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trr.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1385trl c1385trr (by decide +kernel) c1385trl_closed c1385trr_closed
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 438269457
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3f3c00c033c3cf00fc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc3e330f032f3c4c0df034c3e
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 566269457
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30320f34fcd3c343f13034ccd0ff0ff003f0cf000c00f00fc00f1
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33ff8cc30ffb0fe33fb3fe3cf833eccfb03ec3cb3f230f80fe
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 1206269457
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f340f10fc4c0d3fc00fc00c0cf00fc03fc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3fecff8ffe03fb0fec0cb03e30f8cfe
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 244197457
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3ef0fbc0df3c4c0d000b0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 11955237457
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e000f00303c4c0d00c0c3003f00cd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 24755237457
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034f3000c0c300cc00fc
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff30330f8f3ec00c0c3
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 500517457
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230f80f100c00fc30c4c0d
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 564197457
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec00cc0203c4c0df0080fc30c4c3c00c003cf0f3c31
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 565477457
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ec00cc0d00c00fc03c4c32
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 565797457
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c3e03c403003f0c0d
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 8307237457
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0d00c00fc03c4c3e
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 21235237457
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13ff3ffcc3f03fccff00f1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3cd3f37fcd3337ccd30340cdc3343cd
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc03ff3f8ffefffb03f
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 820517457
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0df008c3e30c40f100c00fcc3f30f1
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 16435237457
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c3ec0cc0f100c0cf003f0c0d
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 17715237457
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c3ec0cc0f100c0cf003f0c0d
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 1204197457
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3f3c00c033c3cf00fc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3ef0f8cc2f3c4c0df037cc2
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 2547237457
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00c00fc03c4c3e
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8947237457
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330f8c0d3c340fc00c033003c4f3e
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 15347237457
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff0340f13034cfc00c00fcf3f0c3e
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 435893457
noncomputable def c1405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f03cfc0f0003c000c0f030fc0c0303c
noncomputable def c1405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c7f0fc0c0c430fc3ccf3f33c003f0f0fc
noncomputable def c1405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1405tll c1405tlr
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000cf03efc0fbf002fc334f0020c0f830cd3c037f00dfc3c400f10c3c4f0f10c034f0cd
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1405t⟩
theorem c1405tll_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tll.values = true := by
  decide +kernel
theorem c1405tlr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tlr.values = true := by
  decide +kernel
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1405tll c1405tlr (by decide +kernel) c1405tll_closed c1405tlr_closed
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 1075893457
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0333c3ccf3f33c000f0f03c000c0f0f0fc3c3f03c
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310cff0f3fcfcff0f0fc3fcf3ff3c003f3f0fc
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc334300dfc034f0cd0cfc4f3f1003c4f0f1fc3c7f3f1
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033fc0f8f0fefc3fbf0023cf37f3cd3c008303e
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 10292693457
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c3133f3cfc0ff3c3c0cf003c00c00f030f00fc
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30fbc3e33f8ccdf008c0d33c43f1f03403e
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 23092693457
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7ffcf3f03fc3ff0c31
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f334fcdff37c0d3fc7ff13034ccd
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30ffcfef0f80fe33f8ffe
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 501493457
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00fc0d03c4c0df0c80fc30c4c3c00c003cf0f3c31
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 565493457
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbc0d03c4c0df0c8c3133f3cfcf0f003000f0c3c03f3c31
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 757493457
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0c31fcf00fc33f3c3c0cf003c00c3c3030f0f3c
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfccdf0c8c3e3037c0d03c4cf1f3c4ccd
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1141493457
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc30c7f3c03f0cfcf0f033c00c003c30f0f3c
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfccdf0c8c3e3037c0d03c4cf1f3c4ccd
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 1205493457
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c310ff0cfcf3f0ffcfcf033c3cf0c3c00c003cf0f00fc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3ef0c8c3e33fbc0d3337cf103c4cf13037ccd
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 10294293457
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcfcf00fc33f3c3c0cf003c00c00f030f0f3c
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13cc7f31fff0c31f0c40f1
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3ef0cbf32f3cbccd3f37f0df034f0d3337fcd
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf33fbcfe0cf8f3efcf8ffe
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 23094293457
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7ffcf3f03fc3ff0c31
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f334fcdff37c0d3fc7ff13034ccd
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0f8cfef3f8ffe
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 565501457
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033034c3230f80f100c00fc00c400d
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 757501457
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d00034300d000c7fff0003f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccccff333c0cc303e0f0f8fc330c0c8f3cd3ff34f0cd0cc343f0d3f3343c32
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1141501457
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd303430d3c340f100c00fc00c400d
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 1205501457
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d0c34f0d00c40f100c00fc0ff000d
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cf8cfe30c8f3230f8ffe
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 2613037457
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cccd30c8c3e00c40f100c3c3003f0c0d
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 9013037457
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03f003103c7cf000c3c30fcc3ff0
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e003cf323334fcd30c8c3e
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14259277457
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0334c3e0c0c0f100c0c3003f0c0d
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 14387277457
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e0c0c0c303c4c0d00c0c3003f00cd
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 14899277457
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d3fc4c0d03c4cfc3ff0cf1ffc3cf03fc3c3000c0c3033c00fc
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00ffffe0cccc3ff0fbfcd30f83cd3337ccd3f37cfe
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 15027277457
noncomputable def c1425tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eef000034d43ddf1002b5aa83ddf1056b5aa83ddf1ad6b5aa83ddf100000aa8000000000018001eef00000180000000000d9943ddf100015aa8
noncomputable def c1425tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfb002b5af001eff00015af00001b00075af00001100000ae001eef002b54d401eef056b54d401eefad6b54d4000fb00003af0
noncomputable def c1425tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011846104276) c1425tlll c1425tllr
noncomputable def c1425tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde90000050d01effad6b5af000000000032810001bad6b5af00001b056b5af0000fb056b5af001eff056b5af0000fbad6b5af0
noncomputable def c1425tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde90001555501eefad6b5e453dde90000055501eef002b5e45000f700003e3d0000000015e4501eef00015e4501eef056b5e45
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 81604381749) c1425tlrl c1425tlrr
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34080568335088) c1425tll c1425tlr
noncomputable def c1425trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf7056b5e7d00000ad6b5e6d00007ad6b5e6d000f7002b5e7d0000000eb5e6d3dde9056b55553dde9ad6b55550000700075e6d00007056b5e6d
noncomputable def c1425trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef002aa8a700000ad6bcd9f01eef0000a8a700000ad6bc383000050000068e00000002bc383000001d6bc3830000000ebcd9f
noncomputable def c1425trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766417021) c1425trll c1425trlr
noncomputable def c1425trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7002b57d7000f7000007d7000f7000757d7000f7ad6bcfbf01eefad6aa8a7000f7002bcfbf000f7056bcfbf00000000188cf
noncomputable def c1425trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7ad6b5bf30000700eb5bf300007056b5bf300007ad6bcddf000f7ad6b57d7000070007cddf00007056bcddf0000700015bf3
noncomputable def c1425trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060947843031) c1425trrl c1425trrr
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011936893095) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088417730090325) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xad6b5056b500eb5002b500075000150000300000), (unpackWindows 4 4 5 0xf701eef0000700000), c1425t⟩
theorem c1425tlll_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlll.values = true := by
  decide +kernel
theorem c1425tllr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tllr.values = true := by
  decide +kernel
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011846104276) c1425tlll c1425tllr (by decide +kernel) c1425tlll_closed c1425tllr_closed
theorem c1425tlrl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlrl.values = true := by
  decide +kernel
theorem c1425tlrr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlrr.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 81604381749) c1425tlrl c1425tlrr (by decide +kernel) c1425tlrl_closed c1425tlrr_closed
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34080568335088) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trll_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trll.values = true := by
  decide +kernel
theorem c1425trlr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trlr.values = true := by
  decide +kernel
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766417021) c1425trll c1425trlr (by decide +kernel) c1425trll_closed c1425trlr_closed
theorem c1425trrl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trrl.values = true := by
  decide +kernel
theorem c1425trrr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trrr.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060947843031) c1425trrl c1425trrr (by decide +kernel) c1425trrl_closed c1425trrr_closed
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011936893095) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088417730090325) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 15412397457
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c00fc30c4c0d
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 15412557457
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c00fc30c4c0d
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 15413037457
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13037c3103c4cf133f3cfc00c3c3003f0c31
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f30fbc3e3337ccdf0c803f
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15413997457
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340f133c7cf1f3f0c3100c00fc33f3c31
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0f803ff337c3230f8c3f
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15414157457
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf130340f130c7c3133c43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffc3e33fbc323337ccd30fbcfe
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 16693037457
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c4c0d33340fc00c3c30f0f3c31
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef0c8cf2f3c803f
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 23091437457
noncomputable def c1432tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0f03c3ccf000fc3c330000c3c030f30c3cf30
noncomputable def c1432tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0033cf0cf00c3cf3fc0003cf00f3cc3c
noncomputable def c1432tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1432tllll c1432tlllr
noncomputable def c1432tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3f3ccfc0f3f330fc003f3c0fc0c3f0f0fc
noncomputable def c1432tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff00ffcf3ff333fc00ff3c3fc0cff0f3fc
noncomputable def c1432tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c1432tllrl c1432tllrr
noncomputable def c1432tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c1432tlll c1432tllr
noncomputable def c1432tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f310ccc733310fcc43c313fff03031cc0c73c31
noncomputable def c1432tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc4fcf10cfc43cf10c3c730f13c3c73cf1
noncomputable def c1432tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1432tlrll c1432tlrlr
noncomputable def c1432tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc037300d3c034fff103fc43ff1cffc4300d
noncomputable def c1432tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc37f30dcfc37330dcf034fc0dff034f30d
noncomputable def c1432tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1432tlrrl c1432tlrrr
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1432tlrl c1432tlrr
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1432tll c1432tlr
noncomputable def c1432trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cdcf334fccdff337f0cd0c33730cd3c3343ccd
noncomputable def c1432trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00bffcd3c00b3fcd3cf37f3cd0ff34ffcd
noncomputable def c1432trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1432trlll c1432trllr
noncomputable def c1432trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8f3c23ff080cc23fc0800c23c308fcc2
noncomputable def c1432trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfbf33e3fcfbfc3efc0f83c3e3f0f8f33e
noncomputable def c1432trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1432trlrl c1432trlrr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c1432trll c1432trlr
noncomputable def c1432trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfe033fbccfe0f3f8f0fef03f830fecc3fbf0fe
noncomputable def c1432trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfffeffffbf3feff3f833fe3cff83ffe
noncomputable def c1432trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c1432trrll c1432trrlr
noncomputable def c1432trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3c3f3f0ffcc3f0c0ff303f3c0fc3c3f
noncomputable def c1432trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3f3fcfcfc0f3f0ccff333f3ccffcf3f
noncomputable def c1432trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246591) c1432trrrl c1432trrrr
noncomputable def c1432trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1432trrl c1432trrr
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c1432t⟩
theorem c1432tllll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllll.values = true := by
  decide +kernel
theorem c1432tlllr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlllr.values = true := by
  decide +kernel
theorem c1432tlll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1432tllll c1432tlllr (by decide +kernel) c1432tllll_closed c1432tlllr_closed
theorem c1432tllrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllrl.values = true := by
  decide +kernel
theorem c1432tllrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllrr.values = true := by
  decide +kernel
theorem c1432tllr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c1432tllrl c1432tllrr (by decide +kernel) c1432tllrl_closed c1432tllrr_closed
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c1432tlll c1432tllr (by decide +kernel) c1432tlll_closed c1432tllr_closed
theorem c1432tlrll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrll.values = true := by
  decide +kernel
theorem c1432tlrlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrlr.values = true := by
  decide +kernel
theorem c1432tlrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1432tlrll c1432tlrlr (by decide +kernel) c1432tlrll_closed c1432tlrlr_closed
theorem c1432tlrrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrrl.values = true := by
  decide +kernel
theorem c1432tlrrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrrr.values = true := by
  decide +kernel
theorem c1432tlrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1432tlrrl c1432tlrrr (by decide +kernel) c1432tlrrl_closed c1432tlrrr_closed
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1432tlrl c1432tlrr (by decide +kernel) c1432tlrl_closed c1432tlrr_closed
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trlll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlll.values = true := by
  decide +kernel
theorem c1432trllr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trllr.values = true := by
  decide +kernel
theorem c1432trll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1432trlll c1432trllr (by decide +kernel) c1432trlll_closed c1432trllr_closed
theorem c1432trlrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlrl.values = true := by
  decide +kernel
theorem c1432trlrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlrr.values = true := by
  decide +kernel
theorem c1432trlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1432trlrl c1432trlrr (by decide +kernel) c1432trlrl_closed c1432trlrr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c1432trll c1432trlr (by decide +kernel) c1432trll_closed c1432trlr_closed
theorem c1432trrll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrll.values = true := by
  decide +kernel
theorem c1432trrlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrlr.values = true := by
  decide +kernel
theorem c1432trrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c1432trrll c1432trrlr (by decide +kernel) c1432trrll_closed c1432trrlr_closed
theorem c1432trrrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrrl.values = true := by
  decide +kernel
theorem c1432trrrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrrr.values = true := by
  decide +kernel
theorem c1432trrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246591) c1432trrrl c1432trrrr (by decide +kernel) c1432trrrl_closed c1432trrrr_closed
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1432trrl c1432trrr (by decide +kernel) c1432trrl_closed c1432trrr_closed
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 23093037457
noncomputable def c1433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf03f0ffc3f3000c3c30f3c0c3c
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d0fc7ff13037f3103c7ffc0ff0ffcf0c7cf1
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1433tll c1433tlr
noncomputable def c1433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8f3ef3cbff230fbc32fcc8fcd3337ccdff340f2
noncomputable def c1433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3ffbffe03f8cfef3f803f
noncomputable def c1433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1433trl c1433trr
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tll.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tlr.values = true := by
  decide +kernel
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433trl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433trl.values = true := by
  decide +kernel
theorem c1433trr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433trr.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1433trl c1433trr (by decide +kernel) c1433trl_closed c1433trr_closed
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 1075933457
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f3c31f3c3c3c00c3c3033c00fc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230f83fdf0f4cfdf3f4ffd
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 10292733457
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc0ff3c31f0f00fc00c3c3003c0cfc
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e33f8c0ff00803ef0f4cfdf3f4c3e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 23092733457
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7c313ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe3ffbc0230f8ffd33f7cfdfff40fe
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 565533457
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbcfdf0f4cfdf0c80f1f3f3c3103f0030f0c3c3c33f0c3d
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1205533457
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff00fc00c3c30f0f03fc
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3230f4cfdf3f4c3e
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 10294333457
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f1ffc4c3dfcc40f13ff3ffcf0c7cf1
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23ff7ffdfcf4cfdf3f7c32
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff3f8ffe3cfbf3e33fbffe
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 23094333457
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7c313ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8ffd33f7cfdfff4cfe
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1075941457
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8ffdf3f43fdfff7c3d03c4c3d03f003033c3cf0f0c4cfd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 10292741457
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff3c3103c4cfc00c00f003f3cfc
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f8cfe303c03ef0f4cfdf008c3e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 23092741457
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c43f10ff0ffc00c03f003f3ffc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3f8ffef008c3ef3f4ffdfff40fe
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 565541457
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbc3103c4cfc00c00fcf3f0c3d
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 1205541457
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3233f7cfd30f8c3df0c40f13ff003003f03fcfff3c3d
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 10294341457
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c00f003f3cfc
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7ff103c7cf10fc4c3d
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbf323ff7ffdf0cbcf2
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffefcf8cfef3fbffe
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 23094341457
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c43f10ff0ffc00c03f003f3ffc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3ef3f4ffdfff4cfe
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 1075949457
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f43fc3ff3ffc03f0cfc00c0cf0f3c3cfc
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0ccc3ef0f8cfe3ff7ffd33f7cfd0ff7c02
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 10292749457
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0ff00f10fc4cfc00c00f003f3cfc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfe303cc3e33f7c0200fbc3e
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 23092749457
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f43f1fff00f130f7cfc0ff00fc00c03f033f0ffc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f8ffefffbc3e03fbc023ff7ffd30f8cfe
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 565549457
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc3df0c8c3ef3f00f100c00fc33f0c3d
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1205549457
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc03c7cfc00c00fc33f03fc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 10294349457
noncomputable def c1453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d0fc4c3df0f7f3d
noncomputable def c1453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1453tll c1453tlr
noncomputable def c1453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff2f0cbf32f3c8c3e
noncomputable def c1453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c1453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1453trl c1453trr
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1453t⟩
theorem c1453tll_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tll.values = true := by
  decide +kernel
theorem c1453tlr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tlr.values = true := by
  decide +kernel
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1453tll c1453tlr (by decide +kernel) c1453tll_closed c1453tlr_closed
theorem c1453trl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453trl.values = true := by
  decide +kernel
theorem c1453trr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453trr.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1453trl c1453trr (by decide +kernel) c1453trl_closed c1453trr_closed
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 23094349457
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f43f1fff00f130f7cfc0ff00fc00c03f033f0ffc
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33fbc323ff7ffd30fbcfe
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 244597457
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00cf0020c0f8303d000c000fc003c7c002
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
