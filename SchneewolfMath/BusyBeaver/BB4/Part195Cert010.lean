import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c1521M : Machine 4 := unpackMachine4 549343497
noncomputable def c1521tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c3f3f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1521tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d0fc3400f103034030d3fcf000313c0f0fc3c3ccf00c31
noncomputable def c1521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1521tll c1521tlr
noncomputable def c1521trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e3f0f803f20c0f8f03e3cf34ffcd3c3343ccd3f33400f2
noncomputable def c1521trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fff0fff03fc30ffcc3fc00ffc033fcf830fe0f3fbf303
noncomputable def c1521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1521trl c1521trr
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1521t⟩
theorem c1521tll_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tll.values = true := by
  decide +kernel
theorem c1521tlr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tlr.values = true := by
  decide +kernel
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1521tll c1521tlr (by decide +kernel) c1521tll_closed c1521tlr_closed
theorem c1521trl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trl.values = true := by
  decide +kernel
theorem c1521trr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trr.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1521trl c1521trr (by decide +kernel) c1521trl_closed c1521trr_closed
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 549375497
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef00c3f230fbc3e03c4cfd00c3c30f0f3cfd
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 549383497
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc03f0f83f230f8cfe33f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 549391497
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef00c3f230fbc3e03c4cfd00c3c30f0f3cfd
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1893287497
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cffe33f83fefffbcf103c4cf133f0030c0c3c3cf3f03f2
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 4453287497
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccfe3fcbff2f3f83f230cbc32c3c4030f0f00f1c0cb3f2
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 5733287497
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003ccfe000c0f100c3c3c0fcb003
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 8293287497
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003c0f10fc8c3c00c003cf0f0cfe
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 12133287497
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc03003cc0f0fc8cfe00c3c3c03c4003
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 15973287497
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef00cc3f03c43f200c3c3cf0c4cfe
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 17253287497
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbc0330ffc3200c3c3c03c43f2
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 18533287497
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fc3f200c3c3c03c4cfe
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 21093287497
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3f233fbc0333f3cfc00c3c3c03f00f1
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 23653287497
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc0303c43f200c0c3cf0f00fe
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 24933287497
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fc0c00333f8ffef00fffc03c7f3c00c3c3cf3f03f2
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f0f0ffc3f0fc0ff
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 741295497
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe30cfff2cfc8ff233fbccdc3c4ccdf0f0030f0c303c03c43f2
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 741303497
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d333403100c3c30f0f00f1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3f8ff2c3c83f2cfcbff2
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 741311497
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337c3c00c0c30f0c00f1
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0f8cfef3fbff20fcb3f23fc803e
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 741335497
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf333fbccd0fcbc3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 741343497
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x148d2474000329228100011a48a04000599491d01df6652320077d2348c800000000601eb4800018001de00016300000003281
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bd6000120c0038003796000eca49e58003c692796000f1a468f4000006538201de01d98b40038ecca3d000eca468f40005245382
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973593893) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b5234b3291a49949469165223b300018000), (unpackWindows 4 3 5 0x1de77ac0038000), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973593893) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 741375497
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f43f233f80f100c3c30f0f0cfd
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 741383497
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33f3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 741391497
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f2f0f8cfe03c4cfd00c3c30f0f3cfd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 805287497
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f80f100c3c3cf0c43f2
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 869287497
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fc8cfe03c4030f0f3c32
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 933287497
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33fbc3303c4030f0f03f2
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 2341287497
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc330ff83f233f8ffe33c7cfc03c7c3c00c303033f3cf1
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 4901287497
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb0f1c0cbcfc00c3c3c33f00f1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef0cfff20fcb3f23fc8cfe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 8741287497
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f233fbc3333f3cfc00c0c3cf0f00f1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 12581287497
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8cfefff00f10fc4cfcf3f3c3c00c00f0fcf0ffc
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003ff3300cfc33f3ccc0f
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 16421287497
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc3f233fbcfef3f3c3100c3c3c33f00f1
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 17701287497
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbc33f3f00f100c3c3c33f3c32
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 18981287497
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef0cfcfc00c3c3c33f00f1
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 21541287497
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef0cfcfc00c3c3c33f00f1
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 24101287497
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc33f3f00f100c3c3c33f03f2
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 25381287497
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00f10fc4cfc00c03f0f0f3cfc
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 1125295497
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337c3c00c003cc0f00f1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cfff20fcb3f23fc8cfe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 1125303497
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d333403100c3c30f0f00f1
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3f8ff2c3c83f2cfcbff2
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 1125311497
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c30f0f30f1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f803ecfc8ff2ffcb03e
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 1125335497
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd0ff34f0cd003c40cf10cf340f3c0fcf0f03c000c00f300ccf0ff3c
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff33cfcff3f30ffccf0f33f3cc3cfe00fc830fefc0cc33f3
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 1125343497
noncomputable def c1561tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c3c0f0fc3c3ccf0f330000c0f0303f0c0ff30
noncomputable def c1561tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343f0d0c334030d030c400f103034330d
noncomputable def c1561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1561tll c1561tlr
noncomputable def c1561trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f8303e0f0f800f23f334f3cd3ff3403f2
noncomputable def c1561trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff33fc0cffc33fcccff0f3
noncomputable def c1561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1561trl c1561trr
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1561t⟩
theorem c1561tll_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tll.values = true := by
  decide +kernel
theorem c1561tlr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tlr.values = true := by
  decide +kernel
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1561tll c1561tlr (by decide +kernel) c1561tll_closed c1561tlr_closed
theorem c1561trl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561trl.values = true := by
  decide +kernel
theorem c1561trr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561trr.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1561trl c1561trr (by decide +kernel) c1561trl_closed c1561trr_closed
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 1125375497
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f233f8cfd00c3c3c03c7cfd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 1125383497
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfcfd0fc8cfe03c7c3d00c3c3cf0c4cfd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 1125391497
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f2f0f8cfe03c4cfd00c3c30f0f3cfd
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 1189287497
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3333fbcfe03c4030f0f03f2
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 2533287497
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c43f2cfcbc3c00c003cc0f00f1
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc3333fbcfe30cc0cf
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 6373287497
noncomputable def c1567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c43f2cfcbffc00c3c3cf3f00f1
noncomputable def c1567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033f0cfffe33fbcfe3ff8033
noncomputable def c1567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1567tll c1567tlr
noncomputable def c1567trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff3003f3f333cfcf30fccff3
noncomputable def c1567trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1567trl c1567trr
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tll_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tll.values = true := by
  decide +kernel
theorem c1567tlr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tlr.values = true := by
  decide +kernel
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1567tll c1567tlr (by decide +kernel) c1567tll_closed c1567tlr_closed
theorem c1567trl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567trl.values = true := by
  decide +kernel
theorem c1567trr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567trr.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1567trl c1567trr (by decide +kernel) c1567trl_closed c1567trr_closed
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 8933287497
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff80f1f3f3ffc0fc833c3cf0c3c00c0330f0f3f3c
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 12773287497
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3303cc03333f8ffef0cfffc03c7f3c00c3c3cf3f03f2
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00f0fcfff3303cf0f
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 15333287497
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fc3f200c3c3c03c4cfe
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 19173287497
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc3f200c3c3c03c4cfe
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 21733287497
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f233fbc333ff3ffc00c3c3c0ff00f1
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 24293287497
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc3333f80f10fc8cfc00c3c3cf3f3cfe
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 25573287497
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe0fc8cfefff0030f0f3cfc03c7c33
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 37287537
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff83f1fff00f10fcbcfc0ff3c3c00c03f033f0ffc
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 2597319557
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4ccdf33403100c3c30f0f00f1
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbff20fcb3f23fc8c3e
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 15397319557
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30c40f100c0c3cf0f30f1
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33fbcfe00fc0fecfc8ff2ffcb0fe
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1317359557
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830f0fc8ccd3f34cfe03c7cfcfff03f000c00f0f0f03f1
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 2597359557
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fc8cfe03c4030f0f0ccd
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 3877359557
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3f230f8cfe03c4ccd00c3c30f0f00f2
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 7717359557
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f233f80f100c3c3cfcf0ccd
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 8997359557
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8cfe3ff83f23334fcd03c8c3e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 10277359557
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b358e318e001eb18e3763b3580038e0ecd601c638007a8078dd800000000603b36800018001de000123007a8e38dd8
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65382000e00270f40038f1bc55000f1c6f154fd9c631c2d0000000ca04fd98071c2d3f6638c70b4fd98003c35
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4068884027616) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfd980785ee01fa002678807e8f1b9e201fb1c6e7880038138eda0001bc58e0800380037963f660001a98003e378eda
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fb18e2d3c07e8078b4f01fa38e2d3c0000138b1f3f6718e17b80038f16af6000f1c5abd80006378b1f
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089191773678) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40985474) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x471b1e378de231c0e38027001e23188e3100e200240018000), (unpackWindows 4 3 5 0x1fa7ecc0038000), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4068884027616) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089191773678) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40985474) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 16677359557
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f33f83f2f0f833f33c8ccdf337c3c00c3c3003c7cf2
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 20517359557
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff833f0fc8ccd3f34cfe03c7cfcfff3c3c00c00f0fcf03f1
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 21797359557
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f233f80f100c3c3cfcf0ccd
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 23077359557
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff83f23334fcd03c8c3e
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 2597399557
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef03c3f233cbcf2f0f80f133f7c3c00c3c30c0c7cfd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 15397399557
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7cfd
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 1317439557
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cf0fc8cfd3ff4cfe03c43fcfff00fc00c3c3cf3f03f1
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 7717439557
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c3f233f4ffd33fbcfcfff3c3c00c0330fcf00f1
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 8997439557
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff83f233f4ffd03c8c3e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 15397439557
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c4030f0f0cfd
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 16677439557
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c4030f0f0cfd
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 20517439557
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffc3f233f4ffd33fbffc03c7c3c00c03f0f3f03f1
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 21797439557
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ff3ff43f233f80f10fc7cfc00c3c3cfff0cfd
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 23077439557
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffcffd0fc8cfefff00f100c3c3cf3f0cfd
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 37287577
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3f233f8030f0f00f1
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 1381287597
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccfe330c0f100c303cf0f03f2
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 1573287597
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333ccc333fbcfef30cff20fcb3f203c4030c0f3c3cc3c7ff2
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 1701287597
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333ccfe03c43f2030c33cccf303c00c0330f0f3f3c
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 1893287597
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcc3f3cfccff303c00c00f00fc3c3c
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3f0c30f333cffe0fc43f233f8cc3
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 2021287597
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccfe33cc0f100c303cf0f03f2
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 2213287597
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f233f8cf1f3f00f1f3c40fcc3f303c00c3030f0f0cfc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccff03cccf0f3c3f33fcccf33ffbffef3cfff3
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 2341287597
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fccff3c3c00c03f0c0f30fc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccff3333cffe0fc43f233f8cf3
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 2469287597
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00c303cf0f0cfc
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3333c3cf3ff8cf30fc8cfe0ff83f3
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 2533287597
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fccff00fc00c303cf0f30fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf30fc8cfe3ff83f3
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 2597295597
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccfe3fcbff2f3fb00d0fc80f100c3c3cc3c73f2
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 2597335597
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ccfcc340cd0fcbf3c03c433000c0c30f0f300d
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 2597415597
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f3ffc03c4ff000c0cf00fc3c3c
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333c3f2c3f43fdcff4cfe
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 3877335597
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3c003c4f03cccfc33ff03ccf03f30cc3c00330000c330300ccc33cf0
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf33cf830fe0f3f803f2300f8c3cd303340ccd33f34c33e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 3877415597
noncomputable def c1612tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38077de0003001df78318580038dc3e163bee330f8580038dcfe16000e373185800048c01de0001233185800018000000000600f85800018000017dcc600077df7348c
noncomputable def c1612tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f8580774ec01de01dd3b0f8580774ecfff001df78018580774ecc61601dd3b01fc0077de03ff001df78318c0077de0063001df780f8c0077de0fe3001df7831fc0077de0
noncomputable def c1612tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33286487520) c1612tllll c1612tlllr
noncomputable def c1612tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31fa8efb6f4ffea3bedbd01fa8efb6f4c62a3bedbd3f8a8efb6f43fea3bedbd007a8efb6f4062a3bedbd3ff780774ec3fde01dd3b31f780774ec002a3bedbd0f8a8efb6f4
noncomputable def c1612tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f03befb8418c0efbee100003befb840038efbee100303befb84f8c0003badc630000eeb407c0003bad0001b98ca040000efb99d0630000eeb7f8c0003bad
noncomputable def c1612tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1612tllrl c1612tllrr
noncomputable def c1612tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 135157740780) c1612tlll c1612tllr
noncomputable def c1612tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f8f8efbee107fe3befb84f8f8efbee101fe3befb8418f8efbee1c63e3befb871fc0efbee1fff03befb841fc0efbee1c6303befb87f8c0efbee13ff03befb8400f8efbee1
noncomputable def c1612tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f17dcd69807c00775a600017df6a7807c00005a6c63000016980005f7d382000e000de580000065382c7fe3befb87fff8efbee100013194e08003ee63796
noncomputable def c1612tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099393122017) c1612tlrll c1612tlrlr
noncomputable def c1612tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318c0efb5b6fe303bed6d818c0efb5b600303bed6d807c0efb5b63e303bed6d8ffc00775a6c7f001dd69bf8c00775a63e3001dd69b18c00775a607f001dd69bffc00775a6
noncomputable def c1612tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f17df7f8818c5f7dfe200017df7f88003df7dfe200317df7f8b18c00035c6fe30000d71bffc0efb5b63ff03bed6db1fc0efb5b63e30000d718f8c0efb5c6
noncomputable def c1612tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 136380921270) c1612tlrrl c1612tlrrr
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106300929446) c1612tlrl c1612tlrr
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068388826849) c1612tll c1612tlr
noncomputable def c1612trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f8fdf7dfe207ff7df7f88f8fdf7dfe201ff7df7f8818fdf7dfe2c63f7df7f8b1fc5f7dfe2fff17df7f881fc5f7dfe2c6317df7f8bf8c5f7dfe23ff17df7f8800fdf7dfe2
noncomputable def c1612trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31ff8efb7f6fffe3bedfd81ff8efb7f6c63e3bedfdbf8f8efb7f63ffe3bedfd807f8efb7f6063e3bedfd80038efb7f6c7ff7df7f8bfffdf7dfe2003e3bedfd8f8f8efb7f6
noncomputable def c1612trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099477540834) c1612trlll c1612trllr
noncomputable def c1612trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfdf7dafe01ff7df6bfb1fc5f7dafe07f17df6bf8ffc5f7dafefff17df6bf8f8c5f7dafec6317df6bf807c5f7dafe000f7df6bf800c5f7dafe06317df6bfbf8c5f7dafe
noncomputable def c1612trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfe3000270bc00c0ee9c2f063000270bcf8c0009c2fc63000270bcfffdf7dafec7ff7df6bfbf8fdf7dafe3e3f7df6bfb18fdf7dafe07ff7df6bfbfffdf7dafe
noncomputable def c1612trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107340094206) c1612trlrl c1612trlrr
noncomputable def c1612trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100129534) c1612trll c1612trlr
noncomputable def c1612trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318c0071c2ffe3001c70bc18c0071c2ffff03ba70bc07c0071c2f3e3001c70bc1fc0ee9c2f3ff03ba70bf18c0ee9c2f06303ba70bcf8c0ee9c2ffe303ba70bf1fc0ee9c2f
noncomputable def c1612trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e3e3ba70ff18f8ee9c3f003e3ba70fc07f8ee9c3f063e3ba70fc0038009c3f000fb9a70ffffc0071c2f3ff001c70bf1fc0071c2f01f17dc70bc0038ee9c3f
noncomputable def c1612trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 136365677615) c1612trrll c1612trrlr
noncomputable def c1612trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f8c5f6dc5707f17db715cf8c5f6dc5701f17db715c18c5f6dc57c6317db715c0005f6dc57000f7db715f1ff8ee9c3f07fe3ba70fcfff8ee9c3ffffe3ba70fc00c5f6dc57
noncomputable def c1612trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc7ff7db715ffffdf6dc57fe3f7db715c1ffdf6dc573fff7db715c18fdf6dc573e3f7db715c00fdf6dc57c7f17db715fffc5f6dc5701ff7db715f18fdf6dc57
noncomputable def c1612trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1098537950295) c1612trrrl c1612trrrr
noncomputable def c1612trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4367863159871) c1612trrl c1612trrr
noncomputable def c1612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33301634095) c1612trl c1612trr
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068473245666) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x77d8077bee7b98c0018000), (unpackWindows 22 3 5 0x3fffe3ff3ffe0ffff8fe31f3e3e0c7c07f801ffff18fe0ffc03f8fe318c60f8c031801f000600038000), c1612t⟩
theorem c1612tllll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tllll.values = true := by
  decide +kernel
theorem c1612tlllr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlllr.values = true := by
  decide +kernel
theorem c1612tlll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33286487520) c1612tllll c1612tlllr (by decide +kernel) c1612tllll_closed c1612tlllr_closed
theorem c1612tllrl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tllrl.values = true := by
  decide +kernel
theorem c1612tllrr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tllrr.values = true := by
  decide +kernel
theorem c1612tllr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1612tllrl c1612tllrr (by decide +kernel) c1612tllrl_closed c1612tllrr_closed
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 135157740780) c1612tlll c1612tllr (by decide +kernel) c1612tlll_closed c1612tllr_closed
theorem c1612tlrll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlrll.values = true := by
  decide +kernel
theorem c1612tlrlr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlrlr.values = true := by
  decide +kernel
theorem c1612tlrl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099393122017) c1612tlrll c1612tlrlr (by decide +kernel) c1612tlrll_closed c1612tlrlr_closed
theorem c1612tlrrl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlrrl.values = true := by
  decide +kernel
theorem c1612tlrrr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlrrr.values = true := by
  decide +kernel
theorem c1612tlrr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 136380921270) c1612tlrrl c1612tlrrr (by decide +kernel) c1612tlrrl_closed c1612tlrrr_closed
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106300929446) c1612tlrl c1612tlrr (by decide +kernel) c1612tlrl_closed c1612tlrr_closed
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068388826849) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612trlll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trlll.values = true := by
  decide +kernel
theorem c1612trllr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trllr.values = true := by
  decide +kernel
theorem c1612trll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099477540834) c1612trlll c1612trllr (by decide +kernel) c1612trlll_closed c1612trllr_closed
theorem c1612trlrl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trlrl.values = true := by
  decide +kernel
theorem c1612trlrr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trlrr.values = true := by
  decide +kernel
theorem c1612trlr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107340094206) c1612trlrl c1612trlrr (by decide +kernel) c1612trlrl_closed c1612trlrr_closed
theorem c1612trl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100129534) c1612trll c1612trlr (by decide +kernel) c1612trll_closed c1612trlr_closed
theorem c1612trrll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trrll.values = true := by
  decide +kernel
theorem c1612trrlr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trrlr.values = true := by
  decide +kernel
theorem c1612trrl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 136365677615) c1612trrll c1612trrlr (by decide +kernel) c1612trrll_closed c1612trrlr_closed
theorem c1612trrrl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trrrl.values = true := by
  decide +kernel
theorem c1612trrrr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trrrr.values = true := by
  decide +kernel
theorem c1612trrr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1098537950295) c1612trrrl c1612trrrr (by decide +kernel) c1612trrrl_closed c1612trrrr_closed
theorem c1612trr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4367863159871) c1612trrl c1612trrr (by decide +kernel) c1612trrl_closed c1612trrr_closed
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33301634095) c1612trl c1612trr (by decide +kernel) c1612trl_closed c1612trr_closed
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068473245666) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 5221287597
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000ccfef3fb00f3fc83f2cfc80f100c3c3cc3c7ff2
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 5349287597
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0cb0f100c3c3c03c4032
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcfe3fcbff233f8003
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 5413287597
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000ccfef3fb00f3fc83f2cfc80f100c3c3cc3c7ff2
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 5541287597
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfeffc8cfecfcbcf10fc8ff2c3c7cfc03c7c3c00c303033f0cf1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03fffecff8ffe000f0cf
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 5669287597
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0c8c32f0cb0f100c3c3c03c4032
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcfe3fcbff233f8003
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 5733287597
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8ff2ffc8cfec3c43f200c3c3c03c73f2
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333c00fc00cc03f00f00f
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 5925287597
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff230c40f100c0c3cf0f30f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00fc3f8cfef3fb00f
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 5989287597
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fcfeffc8cfe00cf3f2f0c83f2c3c4030f0f00f130c8ff2
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 6053287597
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333cc33f3f8033f0cfff2cfc8ff2c3c4030f0f00f10fc8cfe
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 6181287597
noncomputable def c1622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3c3c00c00f0c3c0cfc
noncomputable def c1622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8ff1c3c43f1cfc7ff1
noncomputable def c1622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1622tll c1622tlr
noncomputable def c1622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cf3fe33fbcfe0ff8ffe
noncomputable def c1622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c1622trl c1622trr
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tll_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tll.values = true := by
  decide +kernel
theorem c1622tlr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tlr.values = true := by
  decide +kernel
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1622tll c1622tlr (by decide +kernel) c1622tll_closed c1622tlr_closed
theorem c1622trl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622trl.values = true := by
  decide +kernel
theorem c1622trr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622trr.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c1622trl c1622trr (by decide +kernel) c1622trl_closed c1622trr_closed
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 6245287597
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00cccfef3fb00f3fc83f2cfc80f100c3c3cc3c7ff2
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 6373287597
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333ffbffe33f8ff2ffcbcfe0fc80f1c3c7cfc00c3c3cfff33f2
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03fff3003f3f3c3cc3f33fcc0cf
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 7781287597
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f233f80c30cf3f3c00c003cf0f00f1
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 7973287597
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333ccfe030c00ffcf00f100c3c3c0cf03f2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 8101287597
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f233f80c30cf3f3c00c0330f0f00f1
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 8293287597
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333ccfe000c303fcf00f100c3c3c0cf03f2
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 8421287597
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ccfe03c43f203cc33c3cf0c3c00c0330f0f3f3c
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 8613287597
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf33f80f3303ff3c03c7c3c00c003c0cf03f2
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 8741287597
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf33f83f10fc8ffefff3f3cf3f3c3c00c03f00cf00f1
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 8805287597
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3ff83f233f80f303c7cfcfff033c00c3c3cfcf03f1
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 8869287597
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8cfe03cff3c00c3c3c0cf00f1
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 8933287597
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cccfe3ff83f303c7cfcfff033c00c3c3cfcf03f2
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 8997295597
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33f830d0fc8ffe03c7cfcfff03f000c00f0f0f03f1
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 8997335597
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f233f80f100c3c3cfcf030d
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 8997415597
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33f833d0fc8ffe03c7cfcfff3c3c00c00f0fcf03f1
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 10277335597
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cffe333c33e0f343f233fbffcfcf3cfc3fc00300cc0cf0f0f00f1
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 10277415597
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cffe333c33e0ff43f233f80f1f3f3ffc3fc003033c03f0f0f03f1
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 11621287597
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccfe000c30ffcf00f100c0330f0f03f2
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 11813287597
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf0c0c0c3003c3f233fbf3c00c3c3c03c4003
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 11941287597
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33f80030c3c0f100c3c3cfcf03f2
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 12133287597
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33f80030c3c0f100c3c3cfcf03f2
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 12325287597
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4c313ff3ffc3cc7f3c33f3c3c00c0c3c3cf3cfc
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c3c0cf333cffe00cccfe0fc80fe0ff8333
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 12453287597
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc3303c43f200c3c3cfcf0cfe
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3c3ff0f333fc0ff3cc00f303c30f
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 12581287597
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3ff83f233f803303c7cfcfff3c3c00c00f0fcf03f1
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 12645287597
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33f80330c3c0f100c3c3cfcf03f2
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 12773287597
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf03ccffe00cc3f30fcbffc03c7f3c00c3c3cf3f0cfe
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 14117287597
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f8cff03c4030f0f03f2
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 15397359597
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfe30fc0f100c3c3cf0c7c0d
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 15397439597
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8cfe03c4030f0f3c3d
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 16677359597
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33fc33ff0f8cfe3cffcf2f334cf203c4030f0c3c3c33343f2
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 16677415597
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03e00fc8f03e3c3f7f3fc003c7f0fd0cff0f0fcfc3f0f03c000c3f030fc0f0f3fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fff3fe0c3fc33fe3c3fbf0fe3cffbf0ff
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 16677439597
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcff0fc8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 18021287597
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf1f3c43f233f3cfc00c3030f0f00f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffef00ccff
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 18149287597
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0cb0f100c3c3c03c7032
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe3fcbff233fbc03
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 18213287597
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff003f3f8003f00fff2cfc8ff2c3c4030f0f00f10fc8cfe
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 18341287597
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fc3f233fbc3c00c0c3c03c7c03
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 18533287597
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0fc8cfe00c3c3c03c7c03
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 18725287597
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfef0cfc3f03c43f200c3c3cf0c4cfe
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 18789287597
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccfff0c83f200c3c3c03c4cfe
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 18853287597
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc3f200c3c3c03c4cfe
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 18981287597
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff33f80f10fc8cfc00c3c3cf3f3c33
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 19109287597
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0fc8cfe00c3c3c03c7cfe
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 19173287597
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc3f200c3c3c03c4cfe
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 20581287597
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0fc8cfe0f0c3fcfff00fc00c3c3cf3f00f1
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 20709287597
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c03f030f3cfc
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8ffe0fc80fe33f83c3
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 20773287597
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c333f8ffe03fc3f1fff00f1f3f00300fc3c3c0ff03f2
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 20901287597
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff83f233f83c3fff3cfc0ff3c3c00c0330fcf00f1
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 21029287597
noncomputable def c1670tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f0fc00ff3f03c000c00ff03c0f0f0fc
noncomputable def c1670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc800f103fc4fffcfcff00ffc0fff3fffc
noncomputable def c1670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1670tll c1670tlr
noncomputable def c1670trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff833fe3cff830fe0cfc80ff20ffc8f0fe
noncomputable def c1670trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff0fffc33ff03f0c30ff3c3fcf3ff
noncomputable def c1670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c1670trl c1670trr
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1670t⟩
theorem c1670tll_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tll.values = true := by
  decide +kernel
theorem c1670tlr_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tlr.values = true := by
  decide +kernel
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1670tll c1670tlr (by decide +kernel) c1670tll_closed c1670tlr_closed
theorem c1670trl_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670trl.values = true := by
  decide +kernel
theorem c1670trr_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670trr.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c1670trl c1670trr (by decide +kernel) c1670trl_closed c1670trr_closed
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 21093287597
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000ccfe3ff830303c43fcfff3f3c00c3c3cf3f03f2
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 21221287597
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc43f233f83f3
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
