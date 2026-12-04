import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1386M : Machine 4 := unpackMachine4 3887501547
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f403f10ccf43f3d3ff0000fc00000f0c03cf000031
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cfe3c03cf30ff0fcbcff20c0cbc0f2f33c830fe
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 5231365547
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0f33fbff130cbcfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 5295365547
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0f33fbff130cbcfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 5999365547
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc0f33fbff130cbcfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 7727381547
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0cd30c8cfe00c43f10000c3c03f000d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 7727397547
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3233f800f00c43f10000c3c03f00cd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 7727413547
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f30c8f3233f80310fc4c3c000030003f00cd
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 7727421547
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c43310fc40fc0000c3c3cf03fc
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe3cc8cf23fc8ffe
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 7727429547
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340310cc43f13cf00fc00000c030f03fc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf3fc8cfe0cc8f3233c8ffe
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 7727453547
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f4c3233f80310000c3c03f03f1
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 7727461547
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4031f0c43f103f0cfc0000c3cf0f3cfc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc32f0c8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 7727493547
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc43f13cf00fc00003c030f03fc
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe3cc8cf23fc8ffe
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 7727501547
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f4c3233f80310000c3c03f03f1
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 7727509547
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc43f13cf00fc00003c030f03fc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf3fc8cfe3cc8cf20fc8ffe
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 9007373547
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef03cc3230343cdf0c803130c40fc000300033f03f1
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 9007381547
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfef037ff13034c32cfc70310fc70fc00000fc00c4ff1
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 9007389547
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d0cc43f130340fc0ff03c00000cc03f00031
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf33f8ffef03c3f2cfcb0f230c80f233c8ff2
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 9007421547
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3034c3233f83f100000fc00c400d
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 9007437547
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8cfe003c3f100000fc00c4c0d
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 9007453547
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f4c3233f80310003c0003f03f1
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 9007461547
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c43f130f7cfc00000fc33f0031
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3233fbffdf3f43fd3ff4c32
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 9007469547
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef03c3fd30cbc3200c43f100000fc33f0c3d
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 9007493547
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3233f83f100000fc00c4c3d
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 9007501547
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f4c3233f83f100000fc00c4c3d
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 9007509547
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f3200f4c3d3cf40310cc40fc00003c00ff03f1
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f33f8ffe33c8ff203f8c0f
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 9007517547
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc4c3d3cf403100000fc0ff0331
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c0cff33cffe33c8ff233fbc0f
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 10415365547
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef00fc3e30c8c3e33f8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 10543365547
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc403100000fcc3f3031
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00fcfe30fbc3e33f8003
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 10863365547
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e00f8c3e33c8c323cc8ff20fc40310cc40fc00000c00ff0032
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fff0ff03f30fc033ff8c033c0c00f
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 11503365547
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e33c83323cc8ff20fc40310cc40fc00000c00ff0c32
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ff0f333c3cfffcfcf33fcff333ffbc3333cfc0f
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 11631365547
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc4c3200000fc00c4cfe
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 11695365547
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc4c3200000fc00c4cfe
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 11759365547
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f100c8c320ff003100000c003f0331
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f000c00f3fc8cfe3ff8c0f
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 11951365547
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc4c3200000fc00c4cfe
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 12015365547
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc4c3200000fc00c4cfe
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 12079365547
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c83f100c8c320ff003100000c003f0331
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f33f8ffe000fc0f
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 12399365547
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f0fc4c3200000fc00c4cfe
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 12591365547
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f130c8f320ff003100000c003f0331
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f33f8ffe00cfc0f
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 12719365547
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83f130c8f320ff003100003c003f0331
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f33f8ffe00cfc0f
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 14127373547
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310fc7cfc00c4c3103f30fc0003000f000cfc
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fcc32f0c8cfe0f34fcdffc4c0df037fcd
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 14127381547
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3fbc0dffc4c0d30cb3f1c0c43f1c3f0000f0000fc00c4ff1
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 14127413547
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31030c400fc0c0f03c3c033f3f300fc303fc0000003f00000c03fcc0
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0fcf33f0c3f83cfe3c0fc30320f0c8f30d3c034fc0d003343332
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14127421547
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fcc0df034c3200c43f10003c0003f000d
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 14127453547
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3d30c8cfe00c43f10003c0003f0c3d
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 14127461547
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c7c310fc4cfc0003c0003f3cfc
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30cbc3233f8ffd33f7cfd0ff7ffd
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 14127469547
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310fc4cfc0003c0003f3cfc
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f8c320ff4ffdfff7c32
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 14127493547
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4c3d00c4ffcfff0331f3f00fc33f03c00003c00f0f03fc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe3fc8cfef0ffffd30c83fd33f7cfd3ff4cf2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 14127501547
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40310fc4c3d03f3cfc0003c00f0f3ffc
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffef0ffcfffff4c32f3f43fd3ff4cfe
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 14127509547
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe30c80fef3f83f130f40fc0003c0000c7c3d
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 15407373547
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c7c310fc4cfc00000fcc3f3cfc
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f8c320f34fcdff37c32
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 15407381547
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f0c43f1cfc7cfc00c70fc00000fc33f3031
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fcc32f0c8cfecf34fcd03370cd0f37fcd
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 15407389547
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f0c43f1cfc7cfc00c70fc00000fc33f3031
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff0fe33fbcfe30cbc32cf34fcdff340fe
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 15407421547
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3716715000a76e2cb40005a6d28100000008a04000012d28100018b38a04aba9db36c42aeb36cdb10000000969400000000400aba800769400018b4da50aba8000281
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558000aa70156dc5ab3d75880ed9e2000b8b4d6d8002b7169ba5d62d9b67897528000382000a0001228aba9db88d9015603b7154055b66dc552aeb36e236400280095b6
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752585517) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136e0edc3716c5a736cced9b66d01da00240038000), (unpackWindows 4 3 5 0x2aea02ac0028000), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752585517) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 15407437547
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cd0cfc4f3f1fcfc40031fc0c4f0fc0000000fcfc3f003f1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3c3fbf0fe0c0cbf0320c3f8f03f
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 15407453547
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbc3f30c8ffdfff7c320fc4031f0c4cfc00000fcf3f03fd
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 15407461547
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc7cfc00000fc33f0031
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233fbffdf3f43fd3ff4c32
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 15407469547
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe30c8ffdfff7c320fc4031f0c4cfc00000fcf3f03fd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 15407493547
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f0f7c31fff00310cc7cfc0ff00fc00003c033f0ffc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33f8ffef0ffc3233cbffd0ff4ffd30c8ff2
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 15407501547
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfdf3f003100000fc33f3c31
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3ffc323ff7ffd30c8cfe
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 15407509547
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffdf0f43310fc7cfd00c7cfc0ff00fc00003c033f3c31
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffffef0ffcff0ff8cfef3f83f2f0c8cf23fc8ffe
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 15407517547
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fdfc0c403f10cff7f0fc0000000fc3c3f00031
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf03f0c0cbf0320c3f80fff
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 16687373547
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40310fc4cfc00000fcc3f3cfc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f8c320f34fcdff37c32
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 16687381547
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70310fc73f133f3cfc00000fcc3f0031
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fcc32f0c8cfecf34fcd03370cd0f37fcd
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 16687389547
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70310fc73f133f3cfc00000fcc3f0031
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff0fe33fbcfe30cbc32cf34fcdff340fe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 16687421547
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf340c3100fc40f0d033f0fffc0000000fc3c3f00031
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0c3f83cfe3c0fff3f20c0cbf0320fccbfff2
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 16687437547
noncomputable def c1451tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a04000012d2815cd67bc6f90055c6f1be45cd71bc6f900558007bcc5cd6001ef300001ef1bbc00000000400000000969400011bc6ef00559ef1be4
noncomputable def c1451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280095b6001e03de348ab980003829ae60000e08002800048a000b78de8b4ab9de37a2d000a03de8b4ab980f7a2d9ae603de8b66b9de37a2d
noncomputable def c1451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98792065) c1451tll c1451tlr
noncomputable def c1451trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ae71bc577a6b9c6f15de2ae67bc577a6b99ef15de000b1bc5778ab980075de9ae6001d778abcde378d29af203de348007de378d29af378de3480029ef15de
noncomputable def c1451trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55c6f4ccf5cd71bd333d735de379c701567bd333d7359ef4ccf015603de71d73580f79c700011bd1e5d735800099f0156000269c055de379c7
noncomputable def c1451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32458647) c1451trl c1451trr
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737795864786) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178dc07bc6f13de200240038000), (unpackWindows 6 3 5 0x26b995735cd602ac0028000), c1451t⟩
theorem c1451tll_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tll.values = true := by
  decide +kernel
theorem c1451tlr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tlr.values = true := by
  decide +kernel
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98792065) c1451tll c1451tlr (by decide +kernel) c1451tll_closed c1451tlr_closed
theorem c1451trl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451trl.values = true := by
  decide +kernel
theorem c1451trr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451trr.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32458647) c1451trl c1451trr (by decide +kernel) c1451trl_closed c1451trr_closed
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737795864786) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 16687453547
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef0fcc323ff7ffdf0c80310fc4cfc00000fcf3f03fd
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 16687461547
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc7cfc00000fc33f0031
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233fbffdf3f43fd3ff4c32
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 16687469547
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0cbffd30c8cfe0ff40310fc4cfc00000fcf3f0ffd
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 16687493547
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558007ac45bd67aceaf0055ceb3abc5bd73aceaf00004eb369400000000400000000969400007acda500559eb3abc
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2adf59d66b5eb780f59ad000b59d66b400280f59ad00000008a04000012d281000159b4a04ab780f59ad
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577729424068) c1455tll c1455tlr
noncomputable def c1455trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab79eb35d6000b3acd6d8ab780075d67ade001d75800280095b62ae20000e09eb88000382000a00012280029eb35b6
noncomputable def c1455trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5bd759d5f3d6f580f57cf015759d5f3c05580008a72adf3acd759eb7ceb35d65bd6000227c05580f57cf
noncomputable def c1455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110874400214) c1455trl c1455trr
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110932867501) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d407aceb33d6600240038000), (unpackWindows 6 3 5 0x1eb7956f5bd602ac0028000), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577729424068) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455trl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455trl.values = true := by
  decide +kernel
theorem c1455trr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455trr.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110874400214) c1455trl c1455trr (by decide +kernel) c1455trl_closed c1455trr_closed
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110932867501) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 16687501547
noncomputable def c1456tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17ddde5400066ef2810001bbbca040001f377958cd6001f35000000022810000000040000000096940156001f350000012d281
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce27cdf734b19eefbbc59c67bbeef140589f37dcd2c679beef16719e6fbbc52c6603e6eb671980f9bad000b9beef14002eefbbc5
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672111533) c1456tll c1456tlr
noncomputable def c1456trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c667cde3b8002df778be2c66001d79a71980075e6000a000122800280095b68ce37ddf734aba80003829aea0000e080029f378be
noncomputable def c1456trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce3bbee77c058e6fb9df8ce39bee77c058eefb9df01560002a9c05880f99df2c677dde3ba719df778ee8cd60002a7e33880f99df
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686937430254) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23856643533) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xddf79bec07cdf773e6e00240038000), (unpackWindows 8 3 5 0x9c6658ce33880b18cd602ac0028000), c1456t⟩
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tll.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlr.values = true := by
  decide +kernel
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672111533) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trl.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trr.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686937430254) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23856643533) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 16687509547
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032fc0c833fd3cff7f3fdfc3f000310000000fc3c3f003f1
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf03ffc0fc33ff0fff8fffe3c3fbf0fe03ffbfffe
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 18095365547
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc3f33fbff130cbcfecfc70310fc70fc00000fc00c4ff1
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 20527373547
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0f34c3233f803100000fc33f03f1
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 20527381547
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fc0cd0f34c3200c43f100000fc33f000d
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 20527389547
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3203f8cfe00c43f100000fc33f03cd
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 20527397547
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340310cc43f133f03fc00003c003f0ffc
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcffe33c8ff233fbc3f
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 20527413547
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcffe3cc8cfef0fc3cd00c43f133f00000c000fc3ff0c32
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 20527421547
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40310cc43fc00000fc33f0ffc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe30c8cf23fc8ffe
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 20527429547
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340310cc43f133f03fc00000c003f0ffc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff3fc8cfe0cc8f3233c8ffe
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 20527453547
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff4c3233f803100000fc33f03f1
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 20527461547
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc7cfc00000fc33f0031
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233fbffdf3f43fd3ff4c32
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 20527469547
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff4c3233f803100000fc33f03f1
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 20527477547
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f33f8ffe33fc3fd00c43f10ff000003f0cfc3ff0c32
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 20527493547
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff00310cc4cfc00003c003f03fc
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe30c8cf23fc8ffe
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 20527501547
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30c8cfef0fc0310fc4cfc00000fc3ff03fd
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 20527509547
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff00310cc4cfc00003c003f03fc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fcff230c8cf20fc8cfe
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21807381547
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3fbccdc034ccd30c8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 21807421547
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcc323cc8cfe0fc430d00000fc00c4ccd
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 21807453547
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3233f80310003c3c03f03f1
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 21807461547
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c310fc7cfc00000fc33f0031
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233fbffdf3f43fd3ff4c32
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 21807477547
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3233f83f100000fc00c4cfd
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 21807493547
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30c8cfef0fc3f133f43fc00000fc00c4ffd
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 21807501547
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30c8cfef0fccfd0ff403100000fc0fc4ffd
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 21807509547
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c83f133f43fd0ff003100003c003f0331
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffe0fc8ff233fbc3f
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 21807517547
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f33f8ffef3fccfd3ff403100000fc0fc4c32
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 23087365547
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f30c8cfe00c400003f03f1
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 24431365547
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff33f83f130c83fc00000fc00c4ffe
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 24559365547
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe03f8cfe0ff83f100000fc00c4c32
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 24751365547
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c323cc8031000030003f03f1
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 24815365547
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20fc4c3233c803100000fc0ff0331
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83c3f0ffcff
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 24879365547
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c83f130c83320ff003100000c003f0331
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f33f8ffe0f0ccff
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 25199365547
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff8c3233f803100000fc0fc43f3
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 25391365547
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc43f130c83fc00003c003f0031
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffe0fcccff
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 25455365547
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff8c3233f803100000fc0fc43f3
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 25519365547
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f130c8cf20ff003100003c003f0331
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffe0fcccff
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 2623397547
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30c8cfe003c3f100000fc00c40cd
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 2623477547
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3fcfec3f4c3233f8c0f
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 5311365547
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0fc4c3200000fc00c4cfe
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 15423437547
noncomputable def c1495tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f100fc7f0310c3c4f0f1fc3f000310000000fc3c3f0f031
noncomputable def c1495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd0c0cbf0cd0cf34f3cdfc03430cd3cfc7f3f13c034f0cd
noncomputable def c1495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1495tll c1495tlr
noncomputable def c1495trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3ccfcf03ffc0fc033f3c3fbf0fe3c0fbf03e0c3f8303f
noncomputable def c1495trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33ffffcfc30ff03cfc3f3f3fcfcf0ff
noncomputable def c1495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258879) c1495trl c1495trr
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1495t⟩
theorem c1495tll_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tll.values = true := by
  decide +kernel
theorem c1495tlr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tlr.values = true := by
  decide +kernel
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1495tll c1495tlr (by decide +kernel) c1495tll_closed c1495tlr_closed
theorem c1495trl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495trl.values = true := by
  decide +kernel
theorem c1495trr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495trr.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258879) c1495trl c1495trr (by decide +kernel) c1495trl_closed c1495trr_closed
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 18111365547
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3f13fc7ff100c703100000fcc3f03f1
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff3fbc03f0ffcff
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 18495365547
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0ffc0330fc0fff0f8c3230f803100000fc0fc4cfe
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 19135365547
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f8c3233f803100000fc0fc7c33
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 130581587
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30334c3200c400003f000d
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 136989587
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c800e00c400003f00cd
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 143389587
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e000c0cd00000fc00c4c32
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 159389587
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e000c0cd00000fc00c4c32
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 172189587
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c803e00c400003f00cd
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 175389587
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0330c803e0f0f03103370fc00000fc00c70cd
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 1410597587
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c83c300c400003f00cd
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 2690597587
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c83c300c400003f00cd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 5250597587
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030f0c0cd00000fc00c4c32
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 7810597587
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c83c300c400003f00cd
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 9090597587
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c83c300c400003f00cd
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 10370597587
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cc40cd0f343fc00000c003f0031
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033cff20cc8f3233c83c3
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 11650597587
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030f0c0cd00000fc00c4c32
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14210597587
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32000c3c300c400d0000c0003f00cd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 15490597587
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc0c4c310334cfc00000fcc3f0031
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0fff3c330cbc320f0cfc3
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 16770597587
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30c83c300c400003f00cd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 18050597587
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc300fc3c330c8c03cf0f03103370fc00000fc00c70cd
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 20610597587
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fcff230c8cf20f0c0cd00c433103f000003003c00ff03cd
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 23170597587
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103343fc00003c003f0031
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fcff203c8cf20fc83c3
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 24450597587
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003030c3c300340cd00000fc00c4c32
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 137037587
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100000fcc3f3031
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f30330c8c0e0c0cf03
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 143437587
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100000fcc3f3031
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f303303b0030c0cf03
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 175437587
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f103370cd00c703100000fcc3f00f1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cf03f00c303cc0ff03
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 5250653587
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f00c40fd0000c3c03f0c32
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 18050653587
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703103f70fc0000c3c03f0031
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3f00c3c3cf0ffc3
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 1410661587
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7031f0c4c3d33f3cfc00000fcc3f0031
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcf0cfc330cbc320f0ffc3
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 2690661587
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7031f0c4c3d33f3cfc00000fcc3f0031
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcf0cfc330cbc320f0ffc3
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 5250661587
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4c32f0c4c3d03f7cfc00c70fc00000fc33f3031
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ffc3003f3c3000c3c33f0c0cf
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 11650661587
noncomputable def c1527tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x54f000140554c0005010267a585d298e19617402686585d0040d96174a6336585d154c01cd14000000080153c01cd1400000b345298de96174
noncomputable def c1527tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x99ea9d79a6386a75e4040d69d79a6335a75e698dea9d7900800b54d4040d59d798d50003c7485400132da6300754d698cd59d79
noncomputable def c1527tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 34049) c1527tlll c1527tllr
noncomputable def c1527tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x18a47363958e91cd8e54062196985a63865a61409a1969850187a5a61698de96985018365a61698cd96985026365a614099e96985
noncomputable def c1527tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x18a65863958e99618e558a6a7a3958e9a9e8e566a6a7a39562969e8e563a5a7a39562959e8e563a567a3959a959e8e566a5a7a395
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 165967782805) c1527tlrl c1527tlrr
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2585435513) c1527tll c1527tlr
noncomputable def c1527trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x99d69e96aa376a7a5aa8dd59e96aa67567a5aa8dd69e96aa37473655a41d1cd95a8014000b0a3c50001c0931400070241d1cd956a37473656a
noncomputable def c1527trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2354735a4f008356795e35473563f000961610c854735a4f00059e408c001a790238dd96196aa6765865aa0002cd200c85473563f
noncomputable def c1527trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 165199455658) c1527trll c1527trlr
noncomputable def c1527trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x18a6a7aa8f8e9a9eaa3d8a5a7aa8f8e969eaa3e6a5a7aa8f62959eaa3e3a567aa8f00835a795e98cd69e57000a9e998e6a567aa8f
noncomputable def c1527trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x298e1a9ea702686a7a9e98dea9ea70267aa7a9c0621a9ea7000a9e9a6c00258669b629961aa3e3a6586a8f9a9961aa3c061ea9ea7
noncomputable def c1527trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 166004763279) c1527trrl c1527trrr
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178456469079) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 165999567765) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x86a7aa8657a5365961a9e69e59e35a3561cd00b007000), (unpackWindows 13 2 6 0x9a98e9629026a630188d521555301054f008000), c1527t⟩
theorem c1527tlll_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tlll.values = true := by
  decide +kernel
theorem c1527tllr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tllr.values = true := by
  decide +kernel
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 34049) c1527tlll c1527tllr (by decide +kernel) c1527tlll_closed c1527tllr_closed
theorem c1527tlrl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tlrl.values = true := by
  decide +kernel
theorem c1527tlrr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tlrr.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 165967782805) c1527tlrl c1527tlrr (by decide +kernel) c1527tlrl_closed c1527tlrr_closed
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2585435513) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trll_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trll.values = true := by
  decide +kernel
theorem c1527trlr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trlr.values = true := by
  decide +kernel
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 165199455658) c1527trll c1527trlr (by decide +kernel) c1527trll_closed c1527trlr_closed
theorem c1527trrl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trrl.values = true := by
  decide +kernel
theorem c1527trrr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trrr.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 166004763279) c1527trrl c1527trrr (by decide +kernel) c1527trrl_closed c1527trrr_closed
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178456469079) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 165999567765) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 14210661587
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0f0cc32f0c83ff30f4031f0c4cfc00000fcf3f00fd
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 15490661587
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7cfc00000fc33f0031
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3233f7cfd30c83c3
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 18050661587
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4c32f0c4c3d03f7cfc00c70fc00000fc33f3031
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 20610661587
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7c31fff00310cc7cfc0ff00fc00003c033f0ffc
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c333c8ff20fffffd30c83fd33f7cfd3ff7c32
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 21890661587
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fd0c0f7f03d003f400313c0c4f0fc0000000fcfc3f3f031
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc0c803c30cffcfffdffff40ffd3cff7f3fd0fff43032
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 24450661587
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf3f003100000fc33f3c31
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f0c3ff3ffcc320ff4ffdfff7c32
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 137069587
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc330c8c0e0f0f03103f70fc00000fc00c70fd
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 143469587
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f00330c8c0e0f0f03103f70fc00000fc00c70fd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 175469587
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0cc3ef00f3c3c3f703103f70fc00000fc00c4c32
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1410677587
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c3cf30cbc320f0c03130c40fc000300033f00fd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 2690677587
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cc0f30c83c3cf0f03103f70fc00000fc00c70fd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 3970677587
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dc0c703d0cf70fc0000cc003f0031
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0f3c33f0cc03c3f703230c8cc3
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 5250677587
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3303c3c330cb003cf0f03103f70fc00000fc00c70fd
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 7810677587
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703100f703d03f30fc000003cc0f0031
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0f3c33f0f0c330c8c03030ccc3
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 9090677587
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcf0cfc3300f0fd30c83c3c0f703100f70fc00000fc00c40fd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 11650677587
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000c3c3003c0fd00000fc00c4c32
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 14210677587
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f703130f70fc0003c0003f0031
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc3ff0c3c3c3f4c32f00f3c3
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 15490677587
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3103f7cfc00000fc33f0031
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f30cbc320f0fc3f
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 18050677587
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0cc3fcf0fc030f0cfc3c3f703103f70fc00000fc00c4c32
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 20610677587
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30c83c300c400003f00fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 21890677587
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30c83c300c400003f00fd
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 24450677587
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00000fc00c4c32
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 137101587
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f100c703100000fcc3f0cf1
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3f038cce03f70fd30cbcce
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 169101587
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f8ffefff43fd3ff4c3233f7c3d03f403100000fc0fc7cfd
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 200973587
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce00c400003f000d
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 200981587
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce00c400003f000d
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 200989587
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433100343fc00000c003f0031
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce0f38ff200c8c3233c800e
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 201013587
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce00c400003f000d
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 201021587
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce00c400003f000d
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 201029587
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc400d0c343fc00000c003f0031
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc80ce0f38f3200c8c320cc8cf2
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 201037587
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433100340cd03f03fc00000c00f00031
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3ce000c3030fc8ff230c80f233c80ce
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 201053587
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203380310000c0003f003d
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 201069587
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce00c400003f003d
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 201077587
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dc0c403d0cf70fc0000cc003f0031
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0f0ce30cb00e0338c03
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 201093587
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f38cf20ff4c323fc803d00c433103f000003003c00ff00fd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 201101587
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30338c32303b0cec3c703103c70fc00000fc00c403d
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 201109587
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433100f43fc00003c003f0031
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce0f383f230c80f233c8ff2
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 201117587
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300380ce030c03d00000fc00c4c32
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 2767365587
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03383c300c400003f0c32
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 16847365587
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03383c300c400003f0c32
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 5349765587
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8ffc00c433103f0cfc00000c030f03fc
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c3fe33c8ff203f8003
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 7909765587
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033cc323cc80fe3cf00fc000030030f0031
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 9189765587
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033c0fe33c8ff20ff83313ff003133f000030f00fc0ff0c32
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 10469765587
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff00313cf00fc00000c030f0cfc
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff83c3033cff20cc8f3233c80fe
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 11749765587
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffc00c433103f0cfc00003c030f03fc
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c3c3033c0fe33c83f23fc83fe
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 14309765587
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0310000c3c03f0c32
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 20709765587
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fc3ff00fc00003c030f0cfc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe30c8cf23fc83fe
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 23269765587
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0ffc00c40fc00003c030f0cfc
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe33c83f23fc83fe
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 24549765587
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0310000c3c03f0c32
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 232981587
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc303fb0fe0f0f03130370fc00000fc00c4c32
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 233021587
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f800d00000fc00c4c0d
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 233053587
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80310003c0003f0c3d
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 233093587
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400003f0c3d
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 233101587
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f100000fc00c4c3d
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe3ff7ffd30c8cfe
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 233109587
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400003f0c3d
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 5356165587
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00000c0c300cfc
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc8c32f0c8cf23cc7f31c0c4331ccc4032
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cfcf0cfc3ff0f0cf
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 7916165587
noncomputable def c1584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00003000cf00fc
noncomputable def c1584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3200c4c32f0cbf32
noncomputable def c1584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1584tll c1584tlr
noncomputable def c1584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80c30f0cccf
noncomputable def c1584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1584trl c1584trr
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584tll_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tll.values = true := by
  decide +kernel
theorem c1584tlr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tlr.values = true := by
  decide +kernel
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1584tll c1584tlr (by decide +kernel) c1584tll_closed c1584tlr_closed
theorem c1584trl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trl.values = true := by
  decide +kernel
theorem c1584trr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trr.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1584trl c1584trr (by decide +kernel) c1584trl_closed c1584trr_closed
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 10476165587
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00000c003f3cfc
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320cc4c32f0c8f32
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1585tll c1585tlr
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fffe0ff8ffe0f0ccfefcf80fe0cfbff230fbc3e3cfbcfe
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
