import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1309M : Machine 4 := unpackMachine4 20517837547
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fcfff0031fcf00fc00000c0f0f3cfc
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fc8cfe3ff8f323334fcd30c8cf2
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 21797837547
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40fc00c40f1f303c3c0003c00fc03f3c
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe00fcf323c34ccd30c8c3e
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 23077837547
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fcfff0031fcf00fc00003c0f0f3cfc
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcff233f8ffe3cc80f23334fcd30c8cf2
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 2597877547
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fbcfdffc4cfd30cb3f1c0c43f1c3f0000f0f00fc00c4ff1
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 20517877547
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff003133f3cfc0003c3c03f03fc
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff33f8ffe0ff4ffd30cbc3f
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 21797877547
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3233f80310003c3c03f03f1
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 23077877547
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3233f80310003c3c03f03f1
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1317917547
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3233f80310003c3c03f03f1
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 7717917547
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8c3233f4ffd3cc8031f3f3ffcfcf00000c03c3c03f03f1
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 8997917547
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7cfc0003c3c03f03fc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8cf233f4ffd30c8ff2
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 10277917547
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fcfff0031fcf00fc00000c0f0f3cfc
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff233f8ffe0cc8f3233f4ffd30c8cf2
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 15397917547
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3233f80310003c3c03f03f1
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 16677917547
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3233f80310003c3c03f03f1
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 20517917547
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff3ffc00c40fc00003c0f0f3cfc
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8cf233f4ffd30c8ff2
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 21797917547
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3233f4ffd33fbffc00c40fc0003c3cf3f03f1
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 23077917547
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff3ffc00c40fc00003c0f0f3cfc
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc8cfe3ff8cf233f4ffd30c83f2
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 104997547
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb00330cbff1f034cfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 168997547
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb00330cbff1f034cfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 296997547
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f3f800330cbff1f034cfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 424997547
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cc323037c0d33f80310fc7c000000c0003f000d
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 744997547
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c0c43f1cfc70fc0000c0003f0031
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfe00ccc32003700df034cfe
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 872997547
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb03330cbff1f034cfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 936997547
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cccfef034c32f3f8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 2601037547
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3f8c0f30cbff1f034cfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 7721037547
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc34f00d3f03400f13f0c4ff3100fc400313f3f0fffc003f0000003000003c3c3f0f031
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0c03c3c0f0c3f8303e0f0f83cfefcfcbfc32ffccbf0320ff3430320f0cbfff2
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 15401037547
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03433cdfcfc433f13cfc4f00dfc0c400313c0c4f0fc0000000fcfc3f003f1
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3c0fff03f0fcfcf0fefc3fbf032fcf3430320c3f8303f
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 20521037547
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3233f83f100000fc00c7c0d
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 23081037547
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc37ccd3037c0d3c340310cc40fc00003c00ff03f1
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccfe3ff803f33c8ff230c8f3203c80fe
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 169077547
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0330cbff1f0f4cfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 297077547
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00ccfef0f4c32f3f8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 489077547
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0f4c3233f83f100000fc00c4c3d
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 745077547
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3d30c8cfe00c43f10003c0003f0c3d
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 937077547
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f83f100000fc00c7c3d
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 1193077547
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfef3f83f100000fc00c7c3d
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 1321117547
noncomputable def c1343tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff00031fc3f003fc30ff0c0fcf03f3c03c00000c03c003f0f0fc
noncomputable def c1343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4f03d03fc43ff13ffc433f13cfc7f0f10c3c4f0f100fc7f3f1
noncomputable def c1343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1343tll c1343tlr
noncomputable def c1343trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fe3c0fbf03e0c3fbf3fd0c0c833fd3c3f7f0fd3cff7f032
noncomputable def c1343trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffcf3c0fcf0ff3ff0cf0cf3c30cf3cffbf3fe3c33cf3cf
noncomputable def c1343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1343trl c1343trr
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1343t⟩
theorem c1343tll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tll.values = true := by
  decide +kernel
theorem c1343tlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlr.values = true := by
  decide +kernel
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1343tll c1343tlr (by decide +kernel) c1343tll_closed c1343tlr_closed
theorem c1343trl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trl.values = true := by
  decide +kernel
theorem c1343trr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trr.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1343trl c1343trr (by decide +kernel) c1343trl_closed c1343trr_closed
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 10281117547
noncomputable def c1344tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33100ff00031fc0c4f0fc000000cc0003f3f0fc
noncomputable def c1344tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc4fcf13c3c7f0f10f3c7fcf1
noncomputable def c1344tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1344tlll c1344tllr
noncomputable def c1344tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd3fcf7ff3d3c3f4f03d0ffc4fff1fffc7f03d
noncomputable def c1344tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbfffd0c0cbf3fdff3f433fd3cff4fffd
noncomputable def c1344tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c1344tlrl c1344tlrr
noncomputable def c1344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1344tll c1344tlr
noncomputable def c1344trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e0ccf8f33efccfbf03e0c3c83cf23c0f8033e
noncomputable def c1344trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3f83cfe3f3f8f0fe3fcfbff3e0c3fbf0fe
noncomputable def c1344trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1344trll c1344trlr
noncomputable def c1344trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0c33cf0cffc33cfffe3cffbf3fe0fffbfffe
noncomputable def c1344trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3c3fcf3ff3ff3cfff33c33cf3cf3c0fcf
noncomputable def c1344trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64719) c1344trrl c1344trrr
noncomputable def c1344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1344trl c1344trr
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1344t⟩
theorem c1344tlll_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tlll.values = true := by
  decide +kernel
theorem c1344tllr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tllr.values = true := by
  decide +kernel
theorem c1344tll_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1344tlll c1344tllr (by decide +kernel) c1344tlll_closed c1344tllr_closed
theorem c1344tlrl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tlrl.values = true := by
  decide +kernel
theorem c1344tlrr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tlrr.values = true := by
  decide +kernel
theorem c1344tlr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c1344tlrl c1344tlrr (by decide +kernel) c1344tlrl_closed c1344tlrr_closed
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1344tll c1344tlr (by decide +kernel) c1344tll_closed c1344tlr_closed
theorem c1344trll_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trll.values = true := by
  decide +kernel
theorem c1344trlr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trlr.values = true := by
  decide +kernel
theorem c1344trl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1344trll c1344trlr (by decide +kernel) c1344trll_closed c1344trlr_closed
theorem c1344trrl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trrl.values = true := by
  decide +kernel
theorem c1344trrr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trrr.values = true := by
  decide +kernel
theorem c1344trr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64719) c1344trrl c1344trrr (by decide +kernel) c1344trrl_closed c1344trrr_closed
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1344trl c1344trr (by decide +kernel) c1344trl_closed c1344trr_closed
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 15401117547
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3233f83f100000fc00c7c3d
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 16681117547
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f03100fc7f0fc0000000fc3c3f00031
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f83032fc0c8f3fd3c3f7f0fd0cff7f3fd
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1346tll c1346tlr
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0fffcff830ff0cff830fe3c3fbf0fe3cffbf0ff
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 20521117547
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfefff4c323ff83f1f0f43fc00000fc00c7cfd
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 23081117547
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff43f1f0f4cfd0ff003100003c003f0331
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffe33fc3ff3fc8cfe30c8cf20fc83fe
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 3884197547
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70310fc73f133f3cfc00000fcc3f0031
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fc3e33fbcfe30cbc32cf34fcdff3403e
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 10284197547
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbfcd30c83cd0cc43f13f37ffc0ff0ffc33f000003000fcf3f0031
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3fffef3f8ffe033ff3effcbc3ef3c8f32fcc8cf23fc8cfe
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 23084197547
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0fc40310cc43cd3ff3cfc0ff00fc00003c033f3ffc
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcffefffb0ff33fbff2f0f83f2f0c8cf23fcbcfe
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 1324237547
noncomputable def c1352tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabc552d8582af0d4b61626bc352d858001d54b61617358007acc0000000040000000096940156001eb30007352d858
noncomputable def c1352tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1567aa5bb1735a5a96ec00007aa5bb000025a96ec001c03d6160abc00f58589af003d6160055a5a96ec
noncomputable def c1352tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661895297112) c1352tlll c1352tllr
noncomputable def c1352tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb54b6cb4ab9b52db2d9ae6d4b6cb4000552d28100000008a04000012d2810000d4b4a04002b52db2d
noncomputable def c1352tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cd696c37840001eb0db9015696c37866b980f5b2d9ae754b6cb400280f5b2d2ae603d6cb400025b0db9
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737078860589) c1352tlrl c1352tlrr
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594941413100) c1352tll c1352tlr
noncomputable def c1352trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55d52d9a601560002698055b52d9a65cd6d4b6698002800048a5cd67ac3784ab980003829ae60000e09735800099e
noncomputable def c1352trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ae67aa56da6b9a5a95b6000a7aa56d8002a5a95b6015603d669973580f59a6000a00256d8ab9a5a95b6
noncomputable def c1352trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594998577574) c1352trll c1352trlr
noncomputable def c1352trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2af603d530a6bdd52d4c2003603d530800dd52d4c20036d4b5308abdb52d4c29af6d4b5308abdd52d4c2
noncomputable def c1352trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cd67adb13d735a5b6c4f01567adb13c0001eb67172ae6001d75a6b980075d6000096d9c5c055a5b6c4f
noncomputable def c1352trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2662209639618) c1352trrl c1352trrr
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661167044022) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22983413217) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1eb54b5a969ea94b5200240038000), (unpackWindows 6 3 5 0x26b995735cd602ac0028000), c1352t⟩
theorem c1352tlll_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlll.values = true := by
  decide +kernel
theorem c1352tllr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tllr.values = true := by
  decide +kernel
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661895297112) c1352tlll c1352tllr (by decide +kernel) c1352tlll_closed c1352tllr_closed
theorem c1352tlrl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlrl.values = true := by
  decide +kernel
theorem c1352tlrr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlrr.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737078860589) c1352tlrl c1352tlrr (by decide +kernel) c1352tlrl_closed c1352tlrr_closed
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594941413100) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trll_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trll.values = true := by
  decide +kernel
theorem c1352trlr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trlr.values = true := by
  decide +kernel
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594998577574) c1352trll c1352trlr (by decide +kernel) c1352trll_closed c1352trlr_closed
theorem c1352trrl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trrl.values = true := by
  decide +kernel
theorem c1352trrr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trrr.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2662209639618) c1352trrl c1352trrr (by decide +kernel) c1352trrl_closed c1352trrr_closed
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661167044022) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22983413217) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 2604237547
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe03c3c3032fc0c8f03e000c403f10000000fc3c3f033cd
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 7724237547
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcd0c0c8003100fc433cd3c3f0fcfc000000c00003f0fffc
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfe03c3cfc3e3fcf830fefcfcbfff20f0cbfc32ffcc8f03e
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 9004237547
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff340c3100fc433cd033f0fffc0000000fc3c3f00031
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fcf830fe0f3fbfff2fc0c83f32fcfc8f03e
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 10284237547
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabadf1dbd400000008a040559ef3bd401573bcef50055f6f3bd4000103a5a500005f1dbbc00000000400000620710000000025a500558007bd4
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb881d228aba800038200017c40e08002800048a000a03df0b4002de77c2d000004b4a040001d2d28100018edca04055e3b7c55
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68035201) c1356tll c1356tlr
noncomputable def c1356trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aea03de78975acef8ec25d6bdbe3b08002df1d5de000a00256d8002c0e95b62aeb7c42a780558000aa60157881ea9975a9ef8ec2
noncomputable def c1356trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdbe34bc055f6f8af600007be205c0004ef8817001fdbe3ba80559ef8af62aeb8ede7880079ef8eea001f3be3ba8055cef8af6
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737357036002) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99723158) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbe3bdbe277c1ef8c76f79dc07bf6f39de67bcef8840e90013881c0038000), (unpackWindows 4 3 5 0x2aea02ac0028000), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68035201) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737357036002) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99723158) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 15404237547
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf3433f13cfc7f3f1fc3f000310000000fc3c3f003f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff0fe03cfc3f3ffc0f830fe0c0cbf0323c0f8f0fe
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 16684237547
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158eca040006e3b28100000008a04055c771de45cd71dc7790000012d28101567ac77900558007acc5cd6001eb300001eb1dbc00000000400000000969400011dc76f17359eb1de4
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156000269800280095b6000a0001228ab980003829ae60000e09735800099e2ae7b8eecb66b9d63bb2d000bb8eecb4002d63bb2d2ae603d6cb66b980f5b2d2ae758eecb66b9ee3bb2d
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672095021) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9af358ee368007ee3b8da001f58ee368abc80f58da9af203d6368abcd63b8da9ae6001d759735ee3b9c62ae6001d759735d63b9c65cd603d6718055d63b9c60157b8ee71800780f58da
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55c776ccf5cd71ddb33c0559eb6ccf00007ad9e5c00047767975cd67adb33c002c7715ee2ae71dc57b8ab99eb15ee9af3b8ee3680029eb15ee9ae67ac57ba6b9c7715ee
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737910438106) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952237510) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdc7758ec07ac7713d6200240038000), (unpackWindows 6 3 5 0x26b995735cd602ac0028000), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672095021) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737910438106) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952237510) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 20524237547
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c6b1aec0156001eb300559eb1aec2ae67ac6bb000059e96940000000040000056cf10000000025a5000056d9694
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15758d6d3400280f5b2d000b58d6cb40003d2d28100000008a0400059e2281000004b4a040005b2d281
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737063672556) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab9c6b6dbe000b67a56d8002d6d95b62ae67adb6f8055d6cf9a6000a0001228002d6cf48a0156000269800280095b6
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb1adb2bc0001eb679700011ad9e5c0559eb6de65cf603d6368abdd6358da5cf758d6368055c6b6de6
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738064292058) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736989545346) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xadb31ad8f5b563501eb1ac4f58d6cfb3d200240038000), (unpackWindows 4 3 5 0x2ae602ac0028000), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737063672556) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738064292058) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736989545346) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 23084237547
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5cc6b1af45ce67ac6bd005c9eb1af45ce71ac6bd00003ce96940000000040000059e710000000025a500558007acc
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b3ce08002d635b652ae60000e0800280f5b2d0000f388a04000012d281000074b4a04ab9d635b4d
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1739c6b6ebe000a00256d8002bce95b65ce67adbaf8055d9e79a6000b679d228ab9d6cf99e01560002698002d6dbcae
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1571adb73c0001eb679700011ad9e5c05c9eb6eee2e7a03d636a73ed6358da2e7b58d636805cc6b6eee
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2696837814490) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d6c7adab1a80f58d627ac6b67bce90013679c0038000), (unpackWindows 6 3 5 0x5cae732ae602ac0028000), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2696837814490) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 3884277547
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70310fc73f133f3cfc00000fcc3f0031
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3e33fbcfe30cbc32cff4ffdfff703e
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
noncomputable def c1362M : Machine 4 := unpackMachine4 1324317547
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fdfffc433fd0ffc403f103fc4fff1f0ff003fc30ff0f0fc0000000fcfc3f00031
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf03f3cf3fefcff83fcffc3f830fe3c3f8f03e0c0cbf032fc0f833fe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 3884317547
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff80fcffc0c8f03e0c3f803f10cff4f0fc0000000fc000c43032
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 7724317547
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff40031030c403f13c3f00cfc000000f00003f0fffc
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cff3e0c3f83cfefcfcbfff20c0cbf0320fcc8f03e
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 10284317547
noncomputable def c1365tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aeb7cfef500558007bd4acd6001ef5000040e969400000000400000660710000000025a500005f3fbbc
noncomputable def c1365tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74b4a0400040e2281000004b4a066badf3fbec01577cfefb2b35df3fbec2aeb7cfefb00000002281
noncomputable def c1365tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661503204308) c1365tlll c1365tllr
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x157981ea98abadf30a9e01560002a980005f3c796000a0001228002e60748aacd60002a7a6ba8000382acd79fdf354aba80003825d679fdf2b400280f7cad5d6603df2b4002e7f7cad01579fdf3540005f30382
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 109015681) c1365tll c1365tlr
noncomputable def c1365trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d66001d778055df3cdd6acd77cf3758abadf3cdce000b03a56d975a9ef9fc25d6bfbe7f0a6badf3cdce
noncomputable def c1365trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9af67be7fc80079ef9ff22af67be7fc8abae7f79e65d677cfd778aba80f79e69aea03de79a6bae7f79e6
noncomputable def c1365trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770962910) c1365trll c1365trlr
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9aebfbe793e6ba9ef9e4f2aebfbe793d759fef9e2f0001fbe605c002fef9e2f2aea7be793eb35fef9afeacd67be6bf8055fef9afe5d77fbe7fc8007fef9ff22af7fbe7fca6bdfef9ff201567be6bf80001ef9817
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605679161330) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671126966) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17cfff7c9ef9cfee03def9840e90013981c0038000), (unpackWindows 7 3 5 0x135d4abaaeb3acd602ac0028000), c1365t⟩
theorem c1365tlll_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tlll.values = true := by
  decide +kernel
theorem c1365tllr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tllr.values = true := by
  decide +kernel
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661503204308) c1365tlll c1365tllr (by decide +kernel) c1365tlll_closed c1365tllr_closed
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 109015681) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trll_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365trll.values = true := by
  decide +kernel
theorem c1365trlr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365trlr.values = true := by
  decide +kernel
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770962910) c1365trll c1365trlr (by decide +kernel) c1365trll_closed c1365trlr_closed
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605679161330) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671126966) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 15404317547
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe03ffc3032fc0c8f03e000c403f10000000fc3c3f033fd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 16684317547
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032fc0c833fd3cff7f3fdfc3f000310000000fc3c3f003f1
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3fe03ffc3ffffc3f833fefc0f830fe3c3f8f3fe
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 20524317547
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b4a040003d2d28100000008a07715d6f9aec2ae75be6bb00005de2281dc56001eb3000056f96940156001eb3000000096940000000040000056ef100000177a5a50055d6f9aec
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3715800099e01560002698002800048a2ae60000e0a2b98000382000b5bbd2297b8df35bad9ee37cd6eb67b880f5bad000a03d6eb57b880f5bad000b7cd6eb4055df35bcd
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99799681) c1368tll c1368tlr
noncomputable def c1368trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2af77cd637a2bddf358de8af603d637a7b8d6f95d62af603d637973d80f58de9ee2001d758ab9e6b7dbe5ee2001d758002d6f95b6000a00256d8002dde95b62ae67adf6f97b8d6f95d6
noncomputable def c1368trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22bde6b7cc75cf79adf31d73d9eb7cc72af67adf31e2bd9eb7cc72af79adf31c0001eb779700019adde5c055e6b7de601567adf79b7159eb7de6dc579adf798002e6b7caf
noncomputable def c1368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1597156579550) c1368trl c1368trr
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23042390438) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b7ce6b73d6f7cd407ad6efbbd200240038000), (unpackWindows 10 3 5 0x173dc57b2af655ce7b8af71dc5602ac0028000), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99799681) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368trl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trl.values = true := by
  decide +kernel
theorem c1368trr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trr.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1597156579550) c1368trl c1368trr (by decide +kernel) c1368trl_closed c1368trr_closed
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23042390438) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 21804317547
noncomputable def c1369tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ee203d6eb400056ef28100019bbca0400280f5baddc56001eb3000000022810000000040000000096940156001eb30000012d281
noncomputable def c1369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdc560002678ab980003828ae60000e08002800048a000b9be6fb4bb8e6f9bed000b5be6fb4bb8d6f9bed8ee35be6fb63b8e6f9bed
noncomputable def c1369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454709033901) c1369tll c1369tlr
noncomputable def c1369trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1779be637b71d80f58de01775be637b71dd6f98de2ee2001d75a3b880075d6000a00256d80029eb7dbe000b7cdf6f805d80f58de
noncomputable def c1369trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdc777cdf31c05d9eb7cc7dc767adf31c05ddf37cc78ee37cdf7980001eb77972ee27adf79a3b89eb7de62ee37cdf7980005f37797
noncomputable def c1369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787598043358) c1369trl c1369trr
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951233958) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf35be6f9b9eb701ea00240038000), (unpackWindows 8 3 5 0xdc7602ee3b89771dc5602ac0028000), c1369t⟩
theorem c1369tll_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tll.values = true := by
  decide +kernel
theorem c1369tlr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tlr.values = true := by
  decide +kernel
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454709033901) c1369tll c1369tlr (by decide +kernel) c1369tll_closed c1369tlr_closed
theorem c1369trl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369trl.values = true := by
  decide +kernel
theorem c1369trr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369trr.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787598043358) c1369trl c1369trr (by decide +kernel) c1369trl_closed c1369trr_closed
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951233958) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 23084317547
noncomputable def c1370tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40ffc000c4f0fc000000fc0003f3f0fc
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcbf0320cfcbf3fd03fc433fd3cff43032
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1370tll c1370tlr
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffffffe0fff8fffe03ffff3fe0cff8f3fe3c3f8f03efc0f830fefc3f80ffe
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1370t⟩
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tll.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tlr.values = true := by
  decide +kernel
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 1327373547
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403130c7c31c3f0cfc000300003f3cfc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0c8cfef3fbfcdffc43cd3f34c32
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 1327381547
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7c31c0c4c310fc4cfcf3f00fc0003000c3f0031
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0f30cbc3233fb3cd3f370cd00340cd0f37fcd
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 1327389547
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7c31c0c4c310fc4cfcf3f00fc0003000c3f0031
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc3f8cfef3f8c32f0c8fcd0f373cdff340fe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1327421547
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c4ff313fff000313c0c400fc3c3f3c3c000003c000f3f000cfc
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cff0ffffc830fe0f3fbf0320fcc83fcd03c3433cd0c0cbf3f2
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 1327437547
noncomputable def c1375tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5580076dc2adcd3b6142eb734ed850badc03b614000700ed8502adc03b614000734ed8502ae4769d2d0ab900074b4bae4001d2d2eb9000010000000000400ab900001000000001da52eb91da74b4
noncomputable def c1375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x76c2ee40559db0bb92aeed3b68b6ebb80eda2d000ad3b68b6ebbb4eda2d000a03b68b400000ed2810000d3b4a057759da76dc0000769db700559da76dc00000008a04abb80eda2d
noncomputable def c1375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089161436) c1375tll c1375tlr
noncomputable def c1375trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29da75b6baee769d69800280075b6baee001d69aebb800038a2aee001d698abb9da75a6000a0000e28055b4e9bc95dd6d3a6f2405580e9bc90156000af257758002bc95dd603a6f24abb800038a
noncomputable def c1375trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15676d1d7d7759db475f0156d3b647c05580ed91f5dd603b647d775b4ed91f0156000247eebbb4ed3c2000076d1c5c00bb4ed3c22aee03b4f0aebb80ed3c22aeed3b4f09775800091f
noncomputable def c1375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087979458) c1375trl c1375trr
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612120263609) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x34ed01da769c0038000), (unpackWindows 6 3 5 0x2ebb95775dd602ac0028000), c1375t⟩
theorem c1375tll_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tll.values = true := by
  decide +kernel
theorem c1375tlr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tlr.values = true := by
  decide +kernel
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089161436) c1375tll c1375tlr (by decide +kernel) c1375tll_closed c1375tlr_closed
theorem c1375trl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375trl.values = true := by
  decide +kernel
theorem c1375trr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375trr.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087979458) c1375trl c1375trr (by decide +kernel) c1375trl_closed c1375trr_closed
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612120263609) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 1327453547
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3233fbffd0ff4ffd30cbc3100c4c3133f0000c0000fcf3f03f1
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 1327461547
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c31f0c4cfc000300003f3cfc
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cbc3233f8ffd33f7cfd0ff7ffd
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 1327469547
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4cfc000300003f3cfc
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8c320ff4ffdfff7c32
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 1327493547
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2add36cd2d2ab74db34b4aadc001d2d0ab71db34b4aadc76cd2d00001db3694000136cda52ab8000010000000000400ab800001000000001da50ab700074b4
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaea03b66b4002b66d9ad0000d9b4a0400280ed9ad2aea03b66b5755cdb36d400000008a057559db36d45d56001db500559db36d4015736cdb5000000ed281
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951261908) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aea001d69aaba80075a6000a0000e28aba800038aaaea0000e29755b669ab90156000ab0575580e9ab9aaead9b66b405580e9ab90156d9a6ae57558002ac1
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156d9b5d3d755b66d74f5d56000207c05580ed74f5d5603b5d3c0029db35b6000b36cd6daabacdb35a6aaea76cd698abacdb35a6000a001d6d8055800081f
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737289123238) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737315051949) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 6 3 5 0x2aba95755d5602ac0028000), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951261908) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737289123238) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737315051949) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 1327501547
noncomputable def c1380tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ce876e62f0b3a00074b4dae876e62f0000000769400000000400abb0000100daec00004036ba00074b4
noncomputable def c1380tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfcbca0400000ed2810000dcbca067b580076ec2ce997e62f005580076ec5ed6001dbb00000002281
noncomputable def c1380tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3760887666876) c1380tlll c1380tllr
noncomputable def c1380tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cf6fcbf2b4b3db72fcaddaf6fcbf2b4b3d80edcad000197e5e5400280edcaddaf603b72b76bdb72fcad
noncomputable def c1380tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ed6fcc77467b5b731dd10166dcc774405980e9dd1000afcbf3357b580e9dd19ed603a77457b5b731dd1
noncomputable def c1380tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728956109) c1380tlrl c1380tlrr
noncomputable def c1380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31168405) c1380tll c1380tlr
noncomputable def c1380trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ed797e5fb67b59db97ed016676e5fb67b58002dd90166fcc77440558002dd95ed6000b7657b59db97ed
noncomputable def c1380trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa76e66f8b3d80075a6000a001d6db6bd800038a016797e5fb4002800038a2af60000e2b6bd80075a6
noncomputable def c1380trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2728887556077) c1380trll c1380trlr
noncomputable def c1380trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166fcbe99d7b5bf2fa679ed6fcbe99e7b5b72fa67016603b699d7b5b72fa670166dcbe99d7b580eda675ed60002c7e7b58000b1f2cf797e571b6bd9db95c62cf676e571b6bde5f95c601560002c7e7b580eda67
noncomputable def c1380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778017214) c1380trl c1380trr
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2728846892497) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197e4edcbf2f6e5e03b40038000), (unpackWindows 8 3 5 0x2cf7b5ec059cf6b5ed602ac0028000), c1380t⟩
theorem c1380tlll_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tlll.values = true := by
  decide +kernel
theorem c1380tllr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tllr.values = true := by
  decide +kernel
theorem c1380tll_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3760887666876) c1380tlll c1380tllr (by decide +kernel) c1380tlll_closed c1380tllr_closed
theorem c1380tlrl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tlrl.values = true := by
  decide +kernel
theorem c1380tlrr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tlrr.values = true := by
  decide +kernel
theorem c1380tlr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728956109) c1380tlrl c1380tlrr (by decide +kernel) c1380tlrl_closed c1380tlrr_closed
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31168405) c1380tll c1380tlr (by decide +kernel) c1380tll_closed c1380tlr_closed
theorem c1380trll_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380trll.values = true := by
  decide +kernel
theorem c1380trlr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380trlr.values = true := by
  decide +kernel
theorem c1380trl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2728887556077) c1380trll c1380trlr (by decide +kernel) c1380trll_closed c1380trlr_closed
theorem c1380trr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380trr.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778017214) c1380trl c1380trr (by decide +kernel) c1380trl_closed c1380trr_closed
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2728846892497) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 1327509547
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd3cfc7f3f100fc4f031fc0c433f1fc3f3c0fc3c3f000fc00003c000303f00031
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c03cfffeffffbf00f03ff8f0fefc3fbf032fcff430320c3f83ffe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 2) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 2607365547
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef03cc323fc7ff133fb0310fc70fc00000fc00c73f1
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 3887421547
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0320c0c8330d00fc40c0d0fc34ffc0003f0fcc000000f0c03cf000031
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3cf00f0c3f83cfe3f03fccf2f0fcbcf320f0cbc332f03cbcff2
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 3887453547
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef03f0323cf7f3d30c80310fc7cc00000cc003f033d
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 3887493547
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf4003100fc4333d3ff0000fc00000f0c03cf000cfc
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cfe3c03cf30ff0fcbcff20c0cbc0f2f33c830fe
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
