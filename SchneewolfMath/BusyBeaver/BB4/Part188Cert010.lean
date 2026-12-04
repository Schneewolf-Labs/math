import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c1400M : Machine 4 := unpackMachine4 14464775297
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3033ccccf3030cc0c033300ccc3303ff0ccfc00ff000fc000300c0c330300cfc33ff0
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff300fc00ff00ffc0fc233ff403c2303f400f103fc400fd03ff4c003
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 14464791297
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c00c0f100c0c3030300fd
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 14464799297
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcc3c3003fcc003033f403c200f0c0cf10fc3000f10fcc000300c0c00f300c03000fd
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 14547847297
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c303ff0030f080cecc0cc313cc4c0c00c03303c300f1
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 14563847297
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fec00c0f100c0c0c30c43c2
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 14570247297
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0ff33fbc3e03fbcfe0f080f1f008c3100c0c0cf0c4c3e
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 14586247297
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fec00c0f100c0c0c30c43c2
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 14592647297
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0b00303c40303030c02
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 14656695297
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0c300ff303c00cc033c0c0cd3c300f13cc003030c033030303c2
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 14656703297
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334033103cc400f10cfc03ff0000c030300c3c0300c
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000fc033f03cfcc00303f340cc200f083003
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 14656711297
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c40cd0c08c0c00c0c303cc0f0c
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030f0c300ff303c00cc030c0cf03
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 14656775297
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc003f0000c03030cc0c033f0
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43fcccff3033cccc03030cccc33333cc
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c0fc23000ccffd003f4c0fd03ff403c2
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff000fcc03f003fc03ff
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 14656791297
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003300c03f03c40fd00c0c3030303c2
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 14784695297
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff303ccccf3003fc03c2303340ccd33334c033
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 14784711297
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203370cd0c080f100c0c3030330f1
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ff0330f0b3c23f080f3
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 14784775297
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fccccf303fcccc333300c0c33033cccffc00ff00ffc033f0000c33030ccfc0300c
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc00ff303fcc3ff300cc03c203f080ffd03fc4c0fd33ff4c03f
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 14784791297
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c2c0cf0f103f4c0c00c0c3003c70fd
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 14851847297
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffc338fc203380330f080f1c3c4c0c00c000c30c73c2
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 14858247297
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303ff0ce00380ce00cf3c200083c203c40303030c31c3c4fc2
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 14883847297
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff0fe3f080fec0cf0f10f08c3100c0c0c03c73c2
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 14890247297
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fc0feff08c3ec3fb3c2f0083c203c40303030c31c3c4fc2
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 14906247297
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff0fe3f080fec0cf0f10f08c3100c0c0c03c73c2
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14912647297
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f0b033c3c4c0200c0c0c03c43c2
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 14976647297
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc33ff0b033f0cc3c2cf080f100c0c0cc3c4fc2
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 15104655297
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03330f000033000c003c300f0000c03030cc0c030f0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033703f130fc400cd003c700f1c033030cccc33003f1
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff080fc2c3f08cfc200f0b03c200f3703cd30f34c3c2
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ffc03fc03ffc0ffcc03f000ccc033000fc00ff
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 15104663297
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff0f083cd030b033003403103c4cf000c0c3030300cd
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 15104679297
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c0cc0f100c0cf030303cd
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 15104695297
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccff3003fcc03303f3403c230fcc0cf10fc3000f10ffc0003003cc030f00c03003cd
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 15104703297
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc00ff00f080fcd03308c033003c4300c03cc433f0000c030f00ffc003cd
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15104711297
noncomputable def c1429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc0300ff00ffc33ff0cc3c033f0000c330300c3c333f0
noncomputable def c1429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f340ff13033403cd0ff333fcccc33033ccccf3000f1
noncomputable def c1429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1429tll c1429tlr
noncomputable def c1429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc03c203f08c03303c083f0233f343302ccc0b3f02
noncomputable def c1429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff300fc00ff30fcc0ff333fccc0ff
noncomputable def c1429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1429trl c1429trr
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1429t⟩
theorem c1429tll_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tll.values = true := by
  decide +kernel
theorem c1429tlr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tlr.values = true := by
  decide +kernel
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1429tll c1429tlr (by decide +kernel) c1429tll_closed c1429tlr_closed
theorem c1429trl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429trl.values = true := by
  decide +kernel
theorem c1429trr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429trr.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1429trl c1429trr (by decide +kernel) c1429trl_closed c1429trr_closed
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15104719297
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ab296ce7c00034f8fd4401a33e3d5522ac812d9f001a2de5d4300004f8fa9800000000600000379718001a2000143006880096a8
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1525b3e650001cb8ca0400071f5281000c04b7914dacce739f08ab2d9ce7c0dacb6739f08ab339ce7c00000003281
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939697846768) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x372e38970000fa94c08d150000483000c000e25c000006530201b4d9cf994d154e73e6501b539cf9940005c65302
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34e7c7eb345539f32fc06d4e7ccbf345496f337cd15367ccbf000096f2e6c068b67c7ab01a339f1eac06d367ccbf
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 924801175) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899047439973) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x273e367c4b78de5f8face736ce696ce7c7812d0013cb8c0018000), (unpackWindows 5 3 5 0xda01a268a80030000), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939697846768) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 924801175) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899047439973) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 15104735297
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c0c00c0c3033c0ccc
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcfc2cff43c2cf0b033
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 15104759297
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0cfffd0f080ff0ff7c0c03c7cf000c0cf03030ffd
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 15104775297
noncomputable def c1433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc333f003fc330f0000c330300c3c033f0
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3333cc0ff3330cc0c033300c0c33033cc
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1433tll c1433tlr
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff300fc00ff00ffc0fc233ff403c230ff40ff1303f403fd03ff4c033
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1433t⟩
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tll.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tlr.values = true := by
  decide +kernel
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 15104791297
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3030ccc00c0c3033c0fcc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f0b033cff43c2cf0b03f
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 15104799297
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x34d4ffc79b006980097a8dd1a0025f80069bff750c000000006000003ff718001a600014337468000c24
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56e804bfed400000032810001fb8ca055cd812fa7c5738ffc79b39ce3ff1e6c9ab604be9f39cd812fa7c
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658114936428) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x97fee6c0030003997000dfb8e65cd350000483000c04bff34000006530200017194c0a8dc0000483
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x34d497ff77d5cda5ff8d3e73697fe34f9ce25ffdc7e6e80025afe6ae25ffdc7573897ff71e6ada5ff8d3
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1493038044863) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3966940413877) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x97fdffb812f0013fb8c0018000), (unpackWindows 13 3 5 0x739c573935739cdab9b9ab7cdd15ba00d3dd1a69a80030000), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658114936428) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1493038044863) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3966940413877) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 15178247297
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0ff03383ce00cc0020f080f100c0c0c33c400e
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 15181447297
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cec0cccf100c0c0c03c43c2
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 15187847297
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccff3003fcc03300f380fce30fcc3ff10c3c40cf10fc30003003cc0300c003c403c2
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 15194247297
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8e2296de6e4068de779b901a20025aa6388cef3c5c0000000ca04068a5b79b98e22dbcf172388812dc5c01a2dbcf1723888000c2400000000600068800050c01a204b7170068cef3c5c
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x336f3d463470dbcf518d1c012dd46000179ea868003012dd46c47004b751800036f330200013bccc0a38880096e1000096de7440005e779d100000194c0800025baa1a
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441922181561) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x311c00098b7000c96de33c00300038973454000120f11c0000483347000262de388a5ba76201a379e9d8b11c4ef3d46000d3bcf518d1c4ef3d4601a296e9d8a388de7a762
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31174ef3beb00293bcefac00a36f3beb345cdbcefaf11736f3beb345d3bcefacd17012dbebc45c04b6facd1c5e778cfc47096de33c0035e778cfc47179de33c00a012dbeb
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900908939471) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374828174662) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbcee96de779b6f3025a00240018000), (unpackWindows 6 3 5 0x311c1a388e2203440030000), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441922181561) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900908939471) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374828174662) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 15197447297
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccff3003fc0f3303f38c03330fcc03c2033c43ff1003c400300c0303f0c0c3c403ce
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 15210247297
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffb0330ff8cfef3f8ffe0f0bcf1f0080f100c0c0c33c7c3e
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 15213447297
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0ccffefff80ff0f08cf1f3c7c0c00c0c0c03c43fe
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 15223047297
noncomputable def c1443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04067b6ed95c7c9edbb6570067812d95c00000000600067800050c7c9e0002891f27812d95c
noncomputable def c1443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194c09f27ddb76c97c9e0025b45f27a5b76c9000176de26406780096a9019e96ddb24067ddb76c9
noncomputable def c1443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39549081) c1443tll c1443tlr
noncomputable def c1443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93e8000120e4f936edbbe33d4000120c00336edbbe000c04b6ef8cf9012dbbe93e404b6ef8cf936edbbe
noncomputable def c1443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd76ddf1e4f95db77b7000c96ddf1e4f925b77b733e40025ede4f900097b733e496ddedccf95db77b7
noncomputable def c1443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320599) c1443trl c1443trr
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57611010) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd2dbb6ed025a00240018000), (unpackWindows 6 3 5 0x24f919f27c9e033c0030000), c1443t⟩
theorem c1443tll_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tll.values = true := by
  decide +kernel
theorem c1443tlr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tlr.values = true := by
  decide +kernel
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39549081) c1443tll c1443tlr (by decide +kernel) c1443tll_closed c1443tlr_closed
theorem c1443trl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trl.values = true := by
  decide +kernel
theorem c1443trr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trr.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320599) c1443trl c1443trr (by decide +kernel) c1443trl_closed c1443trr_closed
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57611010) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 15232695297
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400f10cc33330c033c733300c0300330000c330300ccc3300c
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fc00ff333ccc03f303ff33c2300cc03c20c30b30c20cf08c0f3
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 15232711297
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0cd0c0b30203c70f100c0c3030300cd
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff0330f0b3c23f080f3
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 15232775297
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c43fcccff3033cc0c33330ccccf30300c0ffc33ff0ccfc00030cc0c033f003fc3300c
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303fcc03f003fc03ff03f0b30c200f08cffd303f40ffd0c308c033
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 15232791297
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff3f083c2cf0b033c3f70f103f4c0c00c0c3003c4cc2
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15296695297
noncomputable def c1448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ccc03333f0cc3c33cf0cffc333300fcc00330000c330300ccc33f30
noncomputable def c1448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c43fcc0cf3333cccff3330cc0f3333f0cccc303f0c0c3333ccc
noncomputable def c1448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1448tll c1448tlr
noncomputable def c1448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfccccf30c3cf30f330fcc03c2300ccc3cd03334cccd33f34c0f3
noncomputable def c1448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff033fcccff30ffccf3f003fcc03f0ffcf3ff330cfcc0ff
noncomputable def c1448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c1448trl c1448trr
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1448t⟩
theorem c1448tll_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tll.values = true := by
  decide +kernel
theorem c1448tlr_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tlr.values = true := by
  decide +kernel
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1448tll c1448tlr (by decide +kernel) c1448tll_closed c1448tlr_closed
theorem c1448trl_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448trl.values = true := by
  decide +kernel
theorem c1448trr_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448trr.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c1448trl c1448trr (by decide +kernel) c1448trl_closed c1448trr_closed
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 15296711297
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf020f0830203370cdcc08fcc03c4c0c00c0c3033330f1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff3fcf03fc3fccf30fcc0f33f0b033c3cf3f3
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 15296775297
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c43fcccff3033cc0c33330ccccf30300c0ffc33ff0ccfc00030cc0c033f003fc3300c
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303fcc03f003fc03ff0c3cc0fc2300cccffd303f40ffd00f0b30f3
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 15296791297
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f4ccc00c0c3030300f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f0b03333cc0ff
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 14080647337
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff303003000300f1
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 14144671357
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 14272671357
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 14336671357
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 14464671357
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 14592671357
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 14656671357
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 14912671357
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf08033000800dc0340f100c0c0cc3c4c02
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 14976671357
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330cfc33003400200c0c0c03c43c2
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 15168671357
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c200cc00d00c0c0c03c4002
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 15296671357
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3003fc0033003cc03f3000340002000c0300c003c403c2
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 14272679357
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 14912679357
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00cf3c23f0b033300800dc0340f100c0c0cc3c43c2
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 14272711357
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 14912711357
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcfc20f0b3c200cf002c034002c3c403030300f10034c02
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 14976711357
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330cfc33003400200c0c0c03c43c2
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 14272719357
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2000c00d00c0c0c03c4002
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 14912719357
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c034c02f00b0f100c0c0c03c400d
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff0333f0bfc200ccc33
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 14144751357
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c2c00c03dc0f40f100c0c0cc3c4c02
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 14272751357
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff3f083c2cf08003000803dc0f40f100c0c0cc3c4c02
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 14336751357
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff000f3c23f0b003300803dc0f40f100c0c0cc3c43c2
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 14592751357
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c00c03d00c0c0c03c4c02
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 14912751357
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c2c0cc03dc0f40f100c0c0cc3c4c02
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 14976751357
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303ff0333f0bfc230cc3c2c0f4c02c3c403030300f100f73c2
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 14272759357
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff300c0ff3f083c2cf08003000803dc0f40f100c0c0cc3c7002
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 14464759357
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f100f400c00c0c30f0c0c0c
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ff0fcc03f3f40c20f0803f
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 14912759357
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fffc2cf08fc2c0cfc02c0f4c02c3c403030300f100f43c2
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 15104759357
noncomputable def c1479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3fc3ff0f033f3033c3c3000c0c303cc3cf0
noncomputable def c1479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf7c3d00f4c3d0cf7fcc0cc43cc3333ccc3f300f1
noncomputable def c1479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1479tll c1479tlr
noncomputable def c1479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3330cfc33fccfffd03083fd33f7cfd3ff43c2
noncomputable def c1479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfcc3fffcc03ff0fff3f
noncomputable def c1479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1479trl c1479trr
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tll_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tll.values = true := by
  decide +kernel
theorem c1479tlr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tlr.values = true := by
  decide +kernel
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1479tll c1479tlr (by decide +kernel) c1479tll_closed c1479tlr_closed
theorem c1479trl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479trl.values = true := by
  decide +kernel
theorem c1479trr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479trr.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1479trl c1479trr (by decide +kernel) c1479trl_closed c1479trr_closed
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 14083847377
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380ff03c403030303c2
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 14087071377
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0800e00c40f100c0c3030300cd
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 14087151377
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0f103f70fd00c703100c0c3030300f1
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff003b00e0f0b3c23f08c0e
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 14154247377
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 14282247377
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 14346247377
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 14474247377
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14602247377
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 14666247377
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 14858247377
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e033803303c400200c0c0c30c43c2
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 14922247377
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffc038fc200380330f0800230080f100c0c0cc3c73c2
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 14986247377
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330cfc3300083c200c0c0c03c400e
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 15178247377
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e00cc00200c0c0c03c43c2
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 15306247377
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3003fc0033003cc03f30000803c2000c0300c003c4000e
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 14157447377
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 14285447377
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 14349447377
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14477447377
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 14605447377
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 14669447377
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 14925447377
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00cc00ec03b033cf08c020f080f100c0c0cc3c4fc2
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 14989447377
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00ccc33f0cc3c200c0c0c03c400e
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 15117447377
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc033003830e03cc3f13f300f1303003003c03f033303c2
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 15181447377
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003803303c403030303c2
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 15309447377
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30c380330fcc0f10f08ccc00c0c0c3f3000e
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 14099847377
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380ff03c403030303c2
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 14103159377
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ff0fc00e03083c200fccfd03c40fd303003030c3c3000c7cfd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 14170247377
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 14298247377
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 14362247377
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 14490247377
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 14618247377
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14682247377
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 14938247377
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303ff00e3f0800e00cc3c2c008c02c3c403030300f1000b3c2
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 15002247377
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330cfc3300083c200c0c0c03c400e
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 15130247377
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33303fc30e0f0800e00cc3f13f300f13c3003003c0c0c3330002
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 15194247377
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e00cc00200c0c0c03c43c2
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 15322247377
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc3330c3803303cc3c203c400233300303030f0c3f3000e
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 14173447377
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 14301447377
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 14365447377
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 14493447377
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14621447377
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e000c00200c0c0c03c43c2
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 14685447377
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003800303c403030303c2
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 14877447377
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c4f3103c4ccc00c0c0c3c30fcc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc33303fc0ce0f0800e0c383ce
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14941447377
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0083c2cf0b0f100c0c0c03c4c02
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033003b00e00ccc33
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 15005447377
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00ccc33f0cc3c200c0c0c03c400e
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 15133447377
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0c383c2003803303c4ccc3f30c0c00c00f03c303f1
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 15197447377
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff003803303c403030303c2
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 15325447377
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc30e00cc3f30f08fcc03c4f0c00c0c0c333000e
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 14119111377
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0803e03f80f100c0c0c30c4c0d
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 14119199377
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0803e03f80f100c0c0c30c4c3d
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 14186247377
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03e3f0803ec00cc020f080f100c0c0cc3c73c2
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 14314247377
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ffc0f8fc200f80030f0800230080f100c0c0cc3c73c2
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 14378247377
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff000c03ec0fb003cf08c020f080f100c0c0cc3c4fc2
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 14570247377
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfec00c0fe30fbc3e33f83c2300bc02f0c40303030c3103c403e
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 14634247377
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03ec00cc0200c0c0c03c43c2
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 14890247377
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2300bc020f080f100c0c0c30c70f1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3fb03303fcc3eff0803ec0f80fe
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 14954247377
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03e3f0803ec0ccc020f080f100c0c0cc3c73c2
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 15018247377
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303ff03300fb03e30ccfc20f0b3c2c3c403030300f1300bfc2
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 15210247377
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02f008cf100c0c0c03c7cf1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffec0cc3fef0f8cfef3f8ffe
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 14189447377
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e33c7cf10f0bc0c00c303030300f1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00c0ff33ffffef0f83fe3ff8c03
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 14317447377
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff300c0ffc0f8fc200f80030f08002c0080f100c0c0cc3c73c2
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 14381447377
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00f03e000cc033f083c2cf080f100c0c0cc3c403e
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 14509447377
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e000cc0303c400200c000c30303c2
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 14637447377
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f8c0303c403030303c2
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 14957447377
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303ff03eff0803ec0cf3c2f0083c2c3c403030300f13008fc2
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 15021447377
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33f0cc3c200c0c0c03c403e
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 15149447377
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08fcc03c43f10330ccc00c03f030303cc
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccff303fc0f300f833e30cccf3
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 15341447377
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f8c3303c403030303c2
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 14131847377
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03e0fc43c20cf8ccc3f30c0c00c00f03c300f1
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 14135047377
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf80ff03c403030303c2
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 14205447377
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e000c0c303c400200c000c30303c2
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 14333447377
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f80c303c403030303c2
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 14525447377
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0803e030cf0c00c033030300f1
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 14653447377
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e030c30200c0c0c03c43c2
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 14717447377
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0030c0c0c303c43c200c0c0c3c3003e
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 14845447377
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f80f303c403030303c2
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 14973447377
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc3c200c0c0c03c403e
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 15165447377
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cf83c200f80f303c4ccc3f30c0c00c03f03c303f1
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 15229447377
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33e0f0803e03ccfcc03c4f0c00c0c0c33303f1
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 15293447377
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f80f303c403030303c2
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 15357447377
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f300f833e0fccfcc03c4f0c00c0c0c33303c2
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14272655397
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0020f0800330300f100c0c3000300cd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 14912655397
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c40cdc334c0c00c0c3000300f1
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff033cf08fc200cc03f
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 14083871397
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0800e00fc0f100c0c3030300cd
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 14087071397
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0800e00c40f100c0c3030300cd
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 14272719397
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c0c03f03c40cd00c0c3030300c2
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 14912719397
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0cd330bcc203c70f100c0c3030300cd
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffccccf333f0bfc20ccff33
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 14109543397
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f130f7c3df3c0c0c00c0c3033c3c31
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03fc03f0cfcf3f0f08cce0ff4ffdfff7cce
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 14141543397
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f40f130f40fdf330c0c3330cf000c0c30f3c3c31
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc0ff3cfff3f0fffcfe00fc3c23ff7ffd33f833f
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 14087151397
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc0e0f0b3c23f0803f
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 14087071437
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd30f003100c0c30f0c00f1
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc03803f03fcfc2c3083c2cf0800e
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 14103071437
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc40f130c4f3c00c4331f3c3f3033c3c3000c0c303cc0c3c
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ffc33b30e033803fc0383c20038fcd33343cd030830e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 14080695437
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf3c3cffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3f37fcd0f08ccdf337ffcf3f0ffc03c43cd
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 14080703437
noncomputable def c1575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c4cfcf0f0f3cfcf3cfc
noncomputable def c1575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1575tll c1575tlr
noncomputable def c1575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfc340cd333430d0034c0df034f0d
noncomputable def c1575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c23f37fcd030803f
noncomputable def c1575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1575trl c1575trr
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tll_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tll.values = true := by
  decide +kernel
theorem c1575tlr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tlr.values = true := by
  decide +kernel
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1575tll c1575tlr (by decide +kernel) c1575tll_closed c1575tlr_closed
theorem c1575trl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trl.values = true := by
  decide +kernel
theorem c1575trr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trr.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1575trl c1575trr (by decide +kernel) c1575trl_closed c1575trr_closed
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 14083911437
noncomputable def c1576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c1576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c1576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1576tll c1576tlr
noncomputable def c1576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e3f0bfc20c383c2ffc4ccdf3373c2
noncomputable def c1576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcfcefc383cecf3bfce
noncomputable def c1576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1576trl c1576trr
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tll_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tll.values = true := by
  decide +kernel
theorem c1576tlr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tlr.values = true := by
  decide +kernel
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1576tll c1576tlr (by decide +kernel) c1576tll_closed c1576tlr_closed
theorem c1576trl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576trl.values = true := by
  decide +kernel
theorem c1576trr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576trr.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1576trl c1576trr (by decide +kernel) c1576trl_closed c1576trr_closed
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 14087111437
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20c380f100c3c3030f0ccd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 14099911437
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3c3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc03c200c380f0e0f33433cd0fcf000f10c3343fcd
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 14119111437
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20cf83fe03c4cf100c3c3030f0ccd
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 14131911437
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3e0f0833efcfbccd3f343f1fff00f13337fcd
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 14135111437
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c3ffc0303c0ccf0fcf0000c0f0303c3c0f3f0
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cf80f3e003fc3fcd033c430cd0cf3403c2
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 14144719437
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc33f0c3cf0f3cfc3fc3cf00fc00f000c3c3033c3ff0
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3f0c0c33ffcfcfcdff37ccd0fc4ccd0f343c2
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 14272719437
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3c3c33f0ffcffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3cfc03f0cfff3f0f0bfcd03083cd3337ccd3f34303
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 14464719437
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3f0c0c33ffcfcfcdff37ccd03c4ccd0f343c2
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 14528719437
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c30f3c3c3cf0cfc
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1585tll c1585tlr
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3f03fc33f0c0c03f3cfc0c23f37fcdf3340f10334ccd0f343c2
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 14592719437
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3cfc3030cfff3f0f0bfcd00083cd3337ccd3f34003
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 14912719437
noncomputable def c1587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdc3c40cd3ff3ffc03c70cd
noncomputable def c1587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1587tll c1587tlr
noncomputable def c1587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccffc20ccf3330f0b3c2ff34cc2f308fc2
noncomputable def c1587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcf3fc0fc33fccfff3f
noncomputable def c1587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1587trl c1587trr
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tll_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tll.values = true := by
  decide +kernel
theorem c1587tlr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tlr.values = true := by
  decide +kernel
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1587tll c1587tlr (by decide +kernel) c1587tll_closed c1587tlr_closed
theorem c1587trl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587trl.values = true := by
  decide +kernel
theorem c1587trr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587trr.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1587trl c1587trr (by decide +kernel) c1587trl_closed c1587trr_closed
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 15104719437
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc33f3cfc3cf0c3cf0f3f3c3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3cfc3330cfff3fff343cd3f34ccd03c43f1f3343c2
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 15168719437
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3f0ccc33ffcfcfcdff37ccd03c4ccd0f343c2
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 15232719437
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0cfcf3f0f3c30f3c3cfcf0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3f03fc33f0ccc03f3cfc0c23f37fcdf3340f10334ccd0f343c2
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 14109543437
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfdf3c0c3c00c3c3033c3c31
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cfcf3ffcfccce3ff7ffd0f0bcce
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 14141543437
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfef3f43c233f80ff
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 14087151437
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd30f303100c0c30f0c00f1
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc0ec0fc0ff3f0bfc2f3083c2cf08c0e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 14080775437
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf080ff33f7ffc03c7cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 14080783437
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c203fcffd33f7cfd0ff7ffd
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 14080799437
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03ffcfd0f083ff03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 14083847457
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccce03fc0cecf08fc2c33b0f1f0c40f130f003000f303c30c43c2
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
