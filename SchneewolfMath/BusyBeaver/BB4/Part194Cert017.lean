import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1566M : Machine 4 := unpackMachine4 7746015397
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c0f100c000cf030cfd
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 7810015397
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f33f40f20fc803103c400c00c3c30f030c3d
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 7938015397
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c0f100c000cf030cfd
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 8066015397
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c0f100c000cf030cfd
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 8130015397
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f33f40f20fc803103c400c00c3c30f030c3d
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 8258015397
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f2000c0f100c000cf030cfd
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 8386015397
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f33f43f200cfc0c03c400c00c0c3030300fd
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 8578015397
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3300ccc33003c0f133f4c0c00c000cf0303f2
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 8706015397
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0f3ff43f133f43f2ff33f0cf33000c00c00f0f0300f1
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 8770015397
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f200cc0f100c000cf030cfd
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 8834015397
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303ccfd03c83f2f0300f100c3c300030c3d
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 8898015397
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f00ccffd0fc80f303c7cccff33c0c00c000cfc30cfd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 8962015397
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0fc800f33f4c3d03f40f203c7c0c00c7c3000c0c30303003d
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 10245215397
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc800e03c4030f030cfd
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 10261215397
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc800e03c4030f030cfd
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 10293215397
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0fc8cfd3ff403e03c7cccff33c0c00c00f0fc303f1
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 11586015397
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003ccfd00c3c0c03c43f2
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 11906015397
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003ccfd00c3c0c03c43f2
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 11970015397
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03c83f2000c0f130f7c0c00c3c3000c4cfd
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 12546015397
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f0fc8cfd3ff403303c7cccff33c0c00c00f0fc303f1
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 12610015397
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c033003ccfd00c3c0c03c43f2
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 12674015397
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0f20fc803303c4c3d00c3c30f030cfd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 15422815397
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8cfe30fc0f100c3c0cf0c4cfd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 16654815397
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c0cf0c70f1
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fcccecfc8ff2ffcbcce
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 16670815397
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f7c3100c3c30f0300f1
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffccef3c83f23338c3f
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 16686815397
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3f233fbcfe03c4cfd00c3c0cf0c7c32
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 16693215397
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf032fc0c8f0fd003c430fdfc3f4f3ccfcf33f00c000c0f00c0cf33f031
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcffff3ffc0fc0f3f0fcfff0fe0c0fff3f20cfc8f3f23c3f8f03f
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 16702815397
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30fc3ff0fc8cfdf0cbc3100c3c0c03c4cfe
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 18306015397
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f000cc03f00c0f133f4c0c00c000cf0303f2
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 18946015397
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3f33fcc03c4cccf333c0c00c00f0fc303cc
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcff3ffccc3ffccccf30fcbc330ccfcf3
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 20546015397
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fcffd0fc4cfd0fcbfcc0333cccf03003003c03f0fc300f1
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 20610015397
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f20c0c0f100c3c0c0330cfd
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 20674015397
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330fccfd03c83f203300f100c3c30f030c3d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 20738015397
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f7cccff300f1f033f0c00c00f00fc00cc
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33f3cfc0ff0f0c03f0fc8303030cc3f
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 20866015397
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43f20c0c0cc00c3c0cfc300f1
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 20930015397
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc300ccf333cf000c3c30fcc3c0c
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0fc830330fcffd30f4f3d33f40f2
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 21058015397
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3f2000c30303300f100c3c0cfc30cfd
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 21186015397
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f300cc3333ccc3fc3c0c00c00f033c3f0c
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f0ff4ffd03c43f133f43f2
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 21314015397
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1f3300cc3333fccf033cf0ffc3f3000c3c3003c3f0c
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc33330fc33f0fcbffd33cbcfdfcf4cfd3ff4ff2
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 21378015397
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3f33fcc03c40cc3333c0c00c00f0fc33ccc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f3fccc3f0fc833333cfc3f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 21506015397
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f3ff43f133f43f2ff300ccf333c0c00c00f0fc300f1
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 21570015397
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43f20ccc0cc00c3c0cfc300f1
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21634015397
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc300ccf333cf000c3c30fcc3c0c
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc0f23cf4cfd3ff43f2
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 21698015397
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0cccffd0fc80f303c7cccff33f0c00c3c0c0330cfd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 21762015397
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43f200fc0f100c0c0cf0300fd
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 23061215397
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43f2033bf0c00c0330f0300f1
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 23093215397
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0fc8cfd3ff40fe03c7cccff33c0c00c03f0fc303f1
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 24386015397
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0333ccc0f33c0c00c00f00fc3f0c
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cfc3f20fc4cfd3ff4303
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 24706015397
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0cffd0fc8c3f03c7cccff33c0c00c0330fc30cfd
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 24770015397
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f3ff40f230f4f3d33f43f2
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 25346015397
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0fc8cfd3ff43f303c7cccff33c0c00c03f0fc303f1
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 25410015397
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fccffd0fc8c3f0fc7fcc03c7f0c00c3c0cf330cfd
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 25474015397
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f33ff43f230fffcc03c7f0c00c3c0cf330cfd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 3854815457
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f7c3100c3c3c30c40f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce003c0cecfc8ff2ffcb0ce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 16654815457
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff2f3f70f133f7c3100c3c3c03c4c32
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 2590815457
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3338ff2ffcbccef3f70f133f7c3100c3c3c03c43f2
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 3870815457
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3d33f7cfdf0c40f100c3c30f0f30f1
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fffc8cce0fcb3f23fcbcce
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 8990815457
noncomputable def c1623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c1623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c1623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1623tll c1623tlr
noncomputable def c1623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7f3d30f7c3d3cf40fd
noncomputable def c1623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cfce0fc8ccef33bfce
noncomputable def c1623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1623trl c1623trr
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tll_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tll.values = true := by
  decide +kernel
theorem c1623tlr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tlr.values = true := by
  decide +kernel
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1623tll c1623tlr (by decide +kernel) c1623tll_closed c1623tlr_closed
theorem c1623trl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trl.values = true := by
  decide +kernel
theorem c1623trr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trr.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1623trl c1623trr (by decide +kernel) c1623trl_closed c1623trr_closed
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 14110815457
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cfcf0c40f1f3c3c3c00c3c3033c0cfc
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcce0cfcf3ffff43f2f3f43fd3ff4cce
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 16670815457
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcccef3c83f2f33bcfdf0f4cfdf0c4030f0c3c3c03c4cf2
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 20510815457
noncomputable def c1626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c1626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1f3c7c3133f3cfcfff3f31
noncomputable def c1626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1626tll c1626tlr
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfce333bcceff3bffdf3f4ffdfcf4c3df0f4f3d33f43f2
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1626t⟩
theorem c1626tll_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tll.values = true := by
  decide +kernel
theorem c1626tlr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tlr.values = true := by
  decide +kernel
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1626tll c1626tlr (by decide +kernel) c1626tll_closed c1626tlr_closed
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 21790815457
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3f38ccef33bfcefff7cfd3ff40fdf0f7f3d33f43f2
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 3886815457
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3c30c40f1
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fecfc8ff2ffcb0fe
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 16686815457
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 1342815457
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c4c3d03f30fc00c3c30f0f3c31
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffc8cfe0fcb3f23fcbcfe
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 2622815457
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0c40f100c0c3cf0f30f1
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfecfc8ff2ffcbcfe
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 9022815457
noncomputable def c1632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3fc3ff0f0f0cf000c3c30fcc3cf0
noncomputable def c1632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7c31f3f0ffcfff0331
noncomputable def c1632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1632tll c1632tlr
noncomputable def c1632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffe0fc8cfef3fbffe
noncomputable def c1632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1632trl c1632trr
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632tll_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tll.values = true := by
  decide +kernel
theorem c1632tlr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tlr.values = true := by
  decide +kernel
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1632tll c1632tlr (by decide +kernel) c1632tll_closed c1632tlr_closed
theorem c1632trl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632trl.values = true := by
  decide +kernel
theorem c1632trr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632trr.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1632trl c1632trr (by decide +kernel) c1632trl_closed c1632trr_closed
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 14142815457
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3f43f2f3fbc3df0c40f133f0030f0c3c3cf3f0cfd
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 15422815457
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f7c3100c3c3c03c43f2
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 16702815457
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff03c4cfd00c3c3cf0c43f2
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 20542815457
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c31f0f3cfc00c3c300fc03fc
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcffffff43f233f7cfd3ff4cfe
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 21822815457
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcffffff43f2f3f43fd3ff4cfe
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 1294815477
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bcce3fc83f2cfcbff2f3f70f133f7c3100c3c3c03c7c32
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 2574815477
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f130f4cfd00c7c3100c3c30f0f00f1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8ccef33b3f203cb0f20fc8ff2
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 3854815477
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4032f0c40f100c3c3c30c70f1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce003c0cecfc8ff2ffcb0ce
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 7694815477
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bccef0c8cfdf3f43f203c7c3cf0c7c3000c0c3030f00fd
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 8974815477
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f130f403100c3c30f0f0c31
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce003c0cef0c80f20fc8cce
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 10254815477
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03fc320fc8cce03c4cfd00c3c3cf0c4c32
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 14094815477
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7c3c00c0c3030f3c31
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8ccef33b3f2f3f7c320fc8ff2
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 15374815477
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3c30c40f1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0cecfc8ff2ffcb0ce
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 16654815477
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338ff20fcb3f2ffc8c3233f7cfd03c4030f0f3c31c3c7c32
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 21774815477
noncomputable def c1647tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xed7edefbbc000eddbdefbbc000ed06defbbc000ed03defbbc0000000000180000ed0000048c000ed001efbbc000ed7bdefbbc
noncomputable def c1647tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xeddbf6faa9000ed03f6faa9000ed7bf6faa9000ed001efaa93b5270000028100000000032810000700003695000ed0036faa9
noncomputable def c1647tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1021646404540) c1647tllll c1647tlllr
noncomputable def c1647tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7bdefac900007dedefac101da90000fac90000706defac1000ed7ef6faa9000eddef6faa90000703defac1000077edefac1
noncomputable def c1647tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1db7dbdfbae101db703dfbae101db77bdfbae101db70001bae10000703def6d5000077bdef6d500007dbdef6d501db7001fbae1
noncomputable def c1647tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3688823497) c1647tllrl c1647tllrr
noncomputable def c1647tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1018024098473) c1647tlll c1647tllr
noncomputable def c1647tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1db77ef7bae101db7dbf7bae101db706f7bae101db703f7bae101db77edfbae101db7dedfbae101db70037bae101db77bf7bae1
noncomputable def c1647tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x703df583600000dbdf591e000ed001f552601da90000591e01da9000003820000000065382000007bdf5382000007bdf591e
noncomputable def c1647tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32675556997857) c1647tlrll c1647tlrlr
noncomputable def c1647tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1db77ef6fc3e01db7dbf6fc3e01db706f6fc3e01db703f6fc3e01db7dedefc3e01db70036fc3e01db77bf6fc3e01db706defc3e01db77bdefc3e01db7dbdefc3e01db7001efc3e000077edf583600007dedf583601db70000fc3e01db703defc3e01db77edefc3e
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30180071478) c1647tlrl c1647tlrr
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32671931546337) c1647tll c1647tlr
noncomputable def c1647trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3b53200000797000ed7ef7555e000eddef7555e000eddbf7555e000ed0037555e000ed03f7555e000ed7bf7555e000ed06f7555e
noncomputable def c1647trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3b6f8dedefdbf3b6f806defdbf3b6f87edefdbf3b6f87bdefdbf3b6f80000fdbf3b6f8001efdbf3b6f803defdbf3b6f8dbdefdbf
noncomputable def c1647trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1045601198280127) c1647trlll c1647trllr
noncomputable def c1647trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3b6f803f7bdbf3b6f8dedfbdbf3b6f80037bdbf3b6f806dfbdbf3b6f87bdfbdbf3b6f8dbdfbdbf3b6f87edfbdbf3b6f8001fbdbf3b6f8def6fdbf3b6f80001bdbf3b6f806f6fdbf3b6f803f6fdbf3b6f87bf6fdbf3b6f8dbf6fdbf3b6f87ef6fdbf3b6f803dfbdbf
noncomputable def c1647trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1045601201880511) c1647trll c1647trlr
noncomputable def c1647trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x127bdef7d7000f0001ef7d70001203def7d73b6f8def7bdbf3b6f8dbf7bdbf3b6f806f7bdbf3b6f87ef7bdbf01daa0000f7d7
noncomputable def c1647trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf006f6f7d7000f07bf6f7d7000f0dbf6f7d7000f00036f7d70001206def7d7000127edef7d700012dedef7d7000f003f6f7d7
noncomputable def c1647trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 80998234071) c1647trrll c1647trrlr
noncomputable def c1647trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1daadef7b7d701daa06f7b7d701daa7ef7b7d701daa7bf7b7d701daa0037b7d701daa03f7b7d701daadbf7b7d701daa7edfb7d701daadbdfb7d701daa06dfb7d701daa03dfb7d7000f0def6f7d701daa0001b7d701daa001fb7d701daa7bdfb7d701daadedfb7d7
noncomputable def c1647trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1032922265559) c1647trrl c1647trrr
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1045603278110143) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32675556949054) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 32 4 5 0xdef7b7ef7b06f7bdbf7b7bf7b03f7b0037bdedfb7edfb06dfbdbdfb7bdfb03dfb001fb0001bdef6f7ef6f06f6fdbf6f7bf6f03f6f0036fdedef7edef06defdbdef7bdef03def001ef0000f0000300000), (unpackWindows 5 4 5 0x1db7000ed01da90000700000), c1647t⟩
theorem c1647tllll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tllll.values = true := by
  decide +kernel
theorem c1647tlllr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlllr.values = true := by
  decide +kernel
theorem c1647tlll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1021646404540) c1647tllll c1647tlllr (by decide +kernel) c1647tllll_closed c1647tlllr_closed
theorem c1647tllrl_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tllrl.values = true := by
  decide +kernel
theorem c1647tllrr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tllrr.values = true := by
  decide +kernel
theorem c1647tllr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3688823497) c1647tllrl c1647tllrr (by decide +kernel) c1647tllrl_closed c1647tllrr_closed
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1018024098473) c1647tlll c1647tllr (by decide +kernel) c1647tlll_closed c1647tllr_closed
theorem c1647tlrll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlrll.values = true := by
  decide +kernel
theorem c1647tlrlr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlrlr.values = true := by
  decide +kernel
theorem c1647tlrl_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32675556997857) c1647tlrll c1647tlrlr (by decide +kernel) c1647tlrll_closed c1647tlrlr_closed
theorem c1647tlrr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlrr.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30180071478) c1647tlrl c1647tlrr (by decide +kernel) c1647tlrl_closed c1647tlrr_closed
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32671931546337) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trlll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trlll.values = true := by
  decide +kernel
theorem c1647trllr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trllr.values = true := by
  decide +kernel
theorem c1647trll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1045601198280127) c1647trlll c1647trllr (by decide +kernel) c1647trlll_closed c1647trllr_closed
theorem c1647trlr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trlr.values = true := by
  decide +kernel
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1045601201880511) c1647trll c1647trlr (by decide +kernel) c1647trll_closed c1647trlr_closed
theorem c1647trrll_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trrll.values = true := by
  decide +kernel
theorem c1647trrlr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trrlr.values = true := by
  decide +kernel
theorem c1647trrl_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 80998234071) c1647trrll c1647trrlr (by decide +kernel) c1647trrll_closed c1647trrlr_closed
theorem c1647trrr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trrr.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1032922265559) c1647trrl c1647trrr (by decide +kernel) c1647trrl_closed c1647trrr_closed
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1045603278110143) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 3) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32675556949054) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 23054815477
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bccef3cbc3233c83f233f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 1310815477
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7696f7ca9000e000da5407680b7ca96a4e0000a0407696f94dc01db7be5370000000328100297be6f00ed55ef7bb800285be6f00ed500b7bb800000000600076800048c3b545bdeee0ed50005bc8
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7680b252701da5bb949c076deee5273b537bddd98ed480b77663b525bddd980005f30a1f000e5be60d800066f93823b520016478ed4800038200017cdf344003df376e500000194e08003def9836
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31909182633) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ef92df37cdef7b96f7016e00140018000), (unpackWindows 4 3 5 0x1da76a40038000), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31909182633) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 2590815477
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3ccce3fcbff2f33bc3233f7cfd03c4030f0f3c31c3c43f2
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 3870815477
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3d33f7cfdf0c40f100c3c30f0f30f1
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fffc8cce0fcb3f23fcbcce
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 7710815477
noncomputable def c1652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0c3cf0f3f3cf3c3ff000c3c30fcc003c
noncomputable def c1652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f7f3d33f7cf1f0c7f3103c7ff1
noncomputable def c1652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1652tll c1652tlr
noncomputable def c1652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c83f2ffc8f32fff4c32f0cbf32
noncomputable def c1652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffce333bcce3f38c0f
noncomputable def c1652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1652trl c1652trr
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652tll_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tll.values = true := by
  decide +kernel
theorem c1652tlr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tlr.values = true := by
  decide +kernel
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1652tll c1652tlr (by decide +kernel) c1652tll_closed c1652tlr_closed
theorem c1652trl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652trl.values = true := by
  decide +kernel
theorem c1652trr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652trr.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1652trl c1652trr (by decide +kernel) c1652trl_closed c1652trr_closed
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 8990815477
noncomputable def c1653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf7ff100f4c3dfcc40f1fff0031f0c7cf1
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1653tll c1653tlr
noncomputable def c1653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2ffcbf3203cbcf23ff7ffd03f4cfdf3f7c32
noncomputable def c1653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3f3bfcefc38ccef338c0f
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tll.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tlr.values = true := by
  decide +kernel
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653trl.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653trr.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 14110815477
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0c40f133f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff038ccefff7c320fcbcce
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 16670815477
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c30f0f00f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce33cbcf20fcbcce
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 20510815477
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff1f0f7f3d03c7cf1fff3c31fcc43f1
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2303bc0efccbcf23ff7ffdf0c83f2
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f333bcce3f38c3f
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 21790815477
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c83f2ffcbc32f3f4ffdfff7f32
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffce333bcce3f38c3f
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 23070815477
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b520000e08003c9777e5000fa5ddf94003c970cd50000000ca040038003695000fa5c3354077eb4b4dc01de592d370077cb4b4dc01f32d2ef00000000018001da000123007c964bbc001f3ad2ef01a938000281
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77eb5a5a701de596969c077cb5a5a70001a5c2a7c003eb4b83e000125c2a7c07680b25a7000e592e0d8ef4cb5ad2e3bd3ad6b4b8ef480b2d2e0000b854e08ed4800591e3bd2596b4b8003cb4b83e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd6b52d68b2d00b2d2e125c35a5cb4b2c9600140018000), (unpackWindows 5 3 5 0xef01da76a40038000), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 1326815477
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cfd33c7cf1f3f7c3103c703c00c3030f0f30f1
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef03fcfe0ffbff2cfc8ff233fb3fe
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 2606815477
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fbcf2f0c8cf20fc8cfd03c7c3dc0c4030f0c3c3cf0c7cfd
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 3886815477
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f7032f0c40f100c3c3c30c70f1
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fecfc8ff2ffcb0fe
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 7726815477
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03fc320fc8cfef0c40f100c0c3cf0f0cfd
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 9006815477
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0f0fcbcfdf0c8cfef0f40f130f7c3c00c3c30f0c4cfd
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 14126815477
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff0c83f233f80f133f7c3c00c3c30f0c7cfd
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 15406815477
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 16686815477
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 21806815477
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffc320fc8cfe03c4cfd00c3c3cf0c7cfd
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 23086815477
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 1342815477
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c3c4cfdf3f70fcf0c7c3c00c003c03f00f1
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ccfef3fbff2cfc8ff230f80cf
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 2622815477
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0c40f100c0c3cf0f30f1
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffc8cfe0fcb3f23fcbcfe
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 7742815477
noncomputable def c1671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c1671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1671tll c1671tlr
noncomputable def c1671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f23fcbff2fcc8cf23ff7ffdf0cbcf2
noncomputable def c1671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c1671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1671trl c1671trr
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671tll_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tll.values = true := by
  decide +kernel
theorem c1671tlr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tlr.values = true := by
  decide +kernel
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1671tll c1671tlr (by decide +kernel) c1671tll_closed c1671tlr_closed
theorem c1671trl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trl.values = true := by
  decide +kernel
theorem c1671trr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trr.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1671trl c1671trr (by decide +kernel) c1671trl_closed c1671trr_closed
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 9022815477
noncomputable def c1672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff0f0f3f3c33c3cf000c3c30fcc0ff0
noncomputable def c1672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf7ff130f7c3dfcc40f1fff3c310cc7cf1
noncomputable def c1672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1672tll c1672tlr
noncomputable def c1672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2ffcbf3203cbcf23ff7ffd33f7cfd0ff7c32
noncomputable def c1672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c1672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1672trl c1672trr
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672tll_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tll.values = true := by
  decide +kernel
theorem c1672tlr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tlr.values = true := by
  decide +kernel
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1672tll c1672tlr (by decide +kernel) c1672tll_closed c1672tlr_closed
theorem c1672trl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672trl.values = true := by
  decide +kernel
theorem c1672trr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672trr.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1672trl c1672trr (by decide +kernel) c1672trl_closed c1672trr_closed
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 14142815477
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f133f7cfc00c3c3c33f3c31
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 15422815477
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe0fc8cfe0ffccfdf3f7c3100c3c3c03c7c32
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 16702815477
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf0cbc3100c3c3c03c43f2
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 20542815477
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffdf0c40f10fc43fc3ff3c3c00c03f0f3f3ffc
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffe0fcbc3e33fbffe
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 21822815477
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03c43f133f4ffcfff0cfc00c3c3cf3f3c31
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33fbcfef0c83f2f0fbffe
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 23102815477
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x653820000b7cce08003e56fbcd000e000da54003c56fbcd3b520000e0807be72babc6a4e0000a0407b962babc00000000600076800048c01ef1caeaf00000003281
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7bc7395d701ef9ce575c07680b15a7000115be67c000656f99f01ee58e575c003962b7b6000f1cadf78f7ac739cae3dea02c72b8f7a9639cae3deb9ce72b8003e72b7de
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019115231390) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce731ce4b1c80b1cadf15bf395c72b2c5600140018000), (unpackWindows 5 3 5 0xf701da76a40038000), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019115231390) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 72415497
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdf0f00f100c303030f30f1
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3ce3f3bfce3fcbff2f3f43f2cfc83ce
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 75615497
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00c8cf1f3c4cfd30c40f100c3030f0f30f1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef00c3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 91615497
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf5ad6b24003dd90ac9000ec856b24003c2b5ac90000000ca04003800379500000000601eb4000018001de0001630ef58003ba1
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bd6000100c00056b591e01de01dd8b80038eec83e00017642478000321591e0000c848e0800042b238200015ac8e0800042b591e
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xef5ad615ab215bb203bb00018000), (unpackWindows 4 3 5 0x1de77ac0038000), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 104415497
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00c3fef3f43f23ff8cf1f3c7c3c00c303003c4cfd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 107615497
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3100c3030f0f00f1
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefffbcfe0fcbc3e33f83fe
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 130015497
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc03f3f4cf2f3c80f1f0f7c3c00c3c30c0c4cfd
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 197215497
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c003cf0f00f1
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0ce300fff20fcb3f23fc80ce
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 200415497
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fdf0f0c3100c0c3030f00f1
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ffc80cec33b3f2f3f70320fc8ff2
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 203615497
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfdf3f40f100c3c3c30c70f1
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0cec33bff20fcb3f23fc800e
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
