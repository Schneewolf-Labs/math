import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1526M : Machine 4 := unpackMachine4 21068909217
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333b003300c3f10ff4cf000c00f003c4c0e
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 21068933217
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc43f000c00f033c0ff0
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 21068941217
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcc033f3b00300fcc0e0fc43fd3fc003003c0cf003c4cce
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 21069269217
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc40fd0ff4ff000c00f033c00f1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 21069429217
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03383f10ff43c20fc0ff000c00f033c00f1
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff300c03f0f38fcec00f03f
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 21069589217
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f10ff43c20fc0ff000c00f033c00f1
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3b003300f03f
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 21069909217
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0ff43c23038ff003c40f000c033033c03f1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 21070069217
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f08c0e33083fd03083c20fc433103c4cf000c00f03fc033d
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcf0c03fccff3033c0f0033338fce300f0c3
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 21070229217
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e00083020f080f10fc4cf000c00f03fc03fd
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30cc033f3b003cc0f3c3
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 21070389217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce0f08c0e3c380f10fc4cf000c00f03fc03fd
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30c303c00cc03cc0f3c3
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 21070869217
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd0fc83f133f43fd0fc0ff000c00f033c00f1
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffc00cc0333383ce3f3803f
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 21071029217
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c00f033c00f1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 21071509217
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10ff43f000c00f033c0ff0
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 21071669217
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c00f033c00f1
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 21071829217
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c00f033c00f1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 21071989217
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000cf0e0fc8c0e33380f10fc4cf000c00f03fc03fd
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff0c30f0f303300c3033c0f3c3
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 21068957217
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380033038f0e33380f10fc4cf000c00f03fc03fd
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff0c30f0f303300c3033c0f3c3
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 22348805217
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c03f303803003c7003
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 23628965337
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c0c200c000c03c4c0e
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 23629173217
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c0c200c00f10034c0e
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 23629253217
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fd00f703dc3f4ff003c4cf000c00f00fc03f1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcc0300ff03f3338fce3308fc2303b003
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 23629765217
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03f300f3033c0cc0e3c380f100c0330030b003
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 23629973217
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fcc0f003300cf0330380c233080f100c03310c34f0e
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 23630053217
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0cf40c233080f100c00f00cc43f1
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30c03fc0ff303333b003300cf03
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 23630565337
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f100c000c30300f2
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 23630565537
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcc0300ff03f3338fce33c8ff2303b003
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23631365237
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f103c80cc00c03f000303cc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 23631365277
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0338cf20fc8ff203c43f100c03f00f300f2
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff300c03f0f38fcec00f03f
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 23631365297
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf20fc8ff203c43f100c03f00f300f2
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3b003300f03f
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 23631365337
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce33c8ff230380f10fc43f000c03300f300f2
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 23631365357
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20fc40f233c833100c03f00f300f1
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 23631365377
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e03c8cf23fc80f10fc43f000c00f00f30332
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30cc033f3b003cc0f3c3
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 23631365397
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce3fc8c0e3c383f103c83cc00c03f003c4cf2
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30c303c00cc03cc0f3c3
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 23631365477
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c80f100c03f00ff03f1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 23631365497
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3338cf20fc8ff203c43f100c03f00ff00f2
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff00ff03f3f3b003300c0ff
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 23631365537
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c80f100c03f00ff03f1
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 23631365557
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c80f100c03f00ff03f1
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 23631365577
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203c8cf20fc80f100c03f00ff03f1
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 23631365597
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000cf0e3fc8c0e33383f103c83fc00c03f003c4cf2
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff0c30f0f303300c3033c0f3c3
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 23631573217
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e3338cf23fc8c0e0fc43cd00c033003c40f2
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 23631653217
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c83f100c03f003c43fd
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 719853377
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334c0c00c0c300033c0c
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cc0f3c3ccc0ec0c800ec038033
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 718093577
noncomputable def c1568tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc033f00f3c33cf0ccfc33f300c3c33c30000c33030cccc330f0
noncomputable def c1568tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff000f100ff303fc03ff300fc033f30f3cc30f3033c003f30cfc
noncomputable def c1568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196668) c1568tll c1568tlr
noncomputable def c1568trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30308ccc20cc080f020fc08cfcd00008c3cd3333403cd03f340c02
noncomputable def c1568trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33330cc033330ccc0c0e0f038cfc230f080fc20c038c033
noncomputable def c1568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1568trl c1568trr
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1568t⟩
theorem c1568tll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tll.values = true := by
  decide +kernel
theorem c1568tlr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlr.values = true := by
  decide +kernel
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196668) c1568tll c1568tlr (by decide +kernel) c1568tll_closed c1568tlr_closed
theorem c1568trl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trl.values = true := by
  decide +kernel
theorem c1568trr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trr.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1568trl c1568trr (by decide +kernel) c1568trl_closed c1568trr_closed
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 717781397
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c400c00c0c30f0c300c
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0ccc0203370cd3334c0e
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 8398261217
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0c003100c303030c00f1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc0ec0cc00ff334c0203370cd3334c0e
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 21198261217
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc4cf0f3c00f000c0c30c3c0031
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffcce3038ccec0ccfcdff343cd03370cdcf34c02
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 23758261217
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033403cd00334000dc003700cd003c4f0f0000c430f0000c33030cc3c300f1
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003f30ccc0333c0ccc33330c03b00c230308300230f3433cd00308c033
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 719381337
noncomputable def c1573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00cf0033033030cc3c3303c0c3f030000c03030cc0c00330
noncomputable def c1573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf10f3c40cf1c33c4ccf1c00c400f10033300cc000c700f1
noncomputable def c1573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c1573tll c1573tlr
noncomputable def c1573trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd0c33400cdc0334c0cdc0034c00d3f3c7fcf100037c00d
noncomputable def c1573trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03ccf30efcc38c0330c038330e3c337f0cd0c0cb330e
noncomputable def c1573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1573trl c1573trr
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1573t⟩
theorem c1573tll_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tll.values = true := by
  decide +kernel
theorem c1573tlr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tlr.values = true := by
  decide +kernel
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c1573tll c1573tlr (by decide +kernel) c1573tll_closed c1573tlr_closed
theorem c1573trl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573trl.values = true := by
  decide +kernel
theorem c1573trr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573trr.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1573trl c1573trr (by decide +kernel) c1573trl_closed c1573trr_closed
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 719381397
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f1f3c00cc00c0c3033c30cc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf3333f34c32c3343cdcf34c0e
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 4559701217
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fc8c32c33403203cb0f1003403100c0c3003c40cd
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00cf033003f0ce0f38c0e3fc800e033b3ce
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 21199701217
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc400dcfc70f10fc4ff100c4cf0f3c00f000c0c30c3c00f1
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff33b0ce333b033303bfcd30cb3cdc3343cd3f340ce
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 9679861217
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c80cdc33430d0fc400dcc340f1ccc4f3130c403030c00310cc70f1
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33f00f033cccf3f38c0e3338ff233cbcf2ffcb033
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 12239861217
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f100340cdf3c003100c0c3033c00f1
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3333ccc0cf303b033cf34fcd30c8333
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 21199861217
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x34ff1ffc43f103c70f1cfc7ff0cfc0ff0f3c003030c0cf00fc0031
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffc0ffc3ff0333f3bfcec0fccce30c8c0e3f370cd0f373cdff37cce
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 22479861217
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c3000c4cf1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffccec0cf03f303bc0e03370cd30c8cce
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 4559397217
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b033003cc0e03370cd00c8cce
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 4559717217
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc803203cb0f2c3c40cd00c0c3003c70cd
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f033003c0cf0f3b3ce0038c0e0338033
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 10957797217
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f30008300e300cc00cd303373030000c03030003c40002
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 21196837217
noncomputable def c1584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c1584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff1ffc43f1ffc00f1c3c73f1
noncomputable def c1584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c1584tll c1584tlr
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cc03f03fcfce333bcceff343cdcf34fcd303bfce
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1584t⟩
theorem c1584tll_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tll.values = true := by
  decide +kernel
theorem c1584tlr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tlr.values = true := by
  decide +kernel
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c1584tll c1584tlr (by decide +kernel) c1584tll_closed c1584tlr_closed
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 23758117217
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc033f00f3c33cf0ccfc33f300c3c33c30000c33030cccc330f0
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc08c0c203008330203c080fcd33f3403cd30334cccd30f340002
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc0f33300cccc3300ccc300e030380fc200f08c3c233f083c0e
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc33fc03ffc0ffc00ffc03ff033fc00ff0c3fc3cfc0cff
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 23759557217
noncomputable def c1586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c1586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c8fcdc3343cdcf37fcd
noncomputable def c1586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1586tll c1586tlr
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cc03f03fcfce333bcceffc83f2cfc8ff2303bfce
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tll_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tll.values = true := by
  decide +kernel
theorem c1586tlr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tlr.values = true := by
  decide +kernel
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1586tll c1586tlr (by decide +kernel) c1586tll_closed c1586tlr_closed
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 716853257
noncomputable def c1587tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b9b6aa88aa76ab9a800028076aa89a2201daaa00005aae18000000000600aa380001808a8e0000600aa9daae6a0
noncomputable def c1587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb55c5400055c328100003b55c562a9b9b64542aa601d91522a980764542aa6e6d91500000003281
noncomputable def c1587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648042072744) c1587tll c1587tlr
noncomputable def c1587trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143953400038d954d1573636405555cdb4d4454000ec755340ed574554d0db55d1511555cdb4d
noncomputable def c1587trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4454db566ed1150ed59bb0154db566ed1150000383000b6ab943a688daae53601540000e0c0550ed59bb
noncomputable def c1587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2647981557006) c1587trl c1587trr
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817028893) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x736c01d9b6a8ed5b55d57340018000), (unpackWindows 8 3 5 0x8aa6554e688a22a0154a9a00028000), c1587t⟩
theorem c1587tll_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tll.values = true := by
  decide +kernel
theorem c1587tlr_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tlr.values = true := by
  decide +kernel
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648042072744) c1587tll c1587tlr (by decide +kernel) c1587tll_closed c1587tlr_closed
theorem c1587trl_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587trl.values = true := by
  decide +kernel
theorem c1587trr_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587trr.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2647981557006) c1587trl c1587trr (by decide +kernel) c1587trl_closed c1587trr_closed
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 2) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817028893) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 717013277
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33300c00c30000c3ccc3f330c0030333030cc3c33000cc00030c00c33030c0cc33330
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1f33c43cf1c33c7c0f1033c4ccf1c03c7f30c003c7330cf0c30330c3cc30c0f1
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3030800c2c030800023f337fccd300083ccd33337cccd03337fcf130337c0cdc33373ccd
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3f03ccccf3300ccf30efcc38c0f30cc38300ecc038ccc20330b0cc2f330b330e
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 717173277
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x9b1aebada1571a7a3809b1003ada052ad6245455c008d5626c43aeb682950ce7130014339328005b724ca26440003000000000c00a1c0003000004cc0c00a56dc9c4c
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2f9800da452957a3bdc452800ce1d000393305400324cc15a66003691400000c5010003031404aa6b6ad982a90dab6615bc36ad9856fadab661c5800080d
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 45393355648) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x14000a0e0054cc283a99abadac5a660eb6b16f983adac5be6aeb6b15c82b69eb5920ada7ad5c80369eb514a7a3a644529ab72a59200da7ad4a55ab58bd
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x299ab6b17bbe6adac5ee99836b17b14a39354cc52b24d533be60dac5ed5bc0226d614a0001c0d5bda7a68e2a46ad8188aa5a7a68e55c6ad832af98001123
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 92073416250) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 44368228209) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0xb726adaeb0eb69eada0dac933930ce4cc008003000), (unpackWindows 10 2 6 0x56f2a9be6a662a455c29514a005000), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 45393355648) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 92073416250) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 44368228209) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 717333277
noncomputable def c1590tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c03030cc0c30330
noncomputable def c1590tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c33300c3ccc3f3300c030030c
noncomputable def c1590tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c1590tlll c1590tllr
noncomputable def c1590tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c40cf1c33c400f1ccc30f30cfcc3300f1
noncomputable def c1590tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337fcf10f3c73cf13f3c400cd
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c1590tlrl c1590tlrr
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1590tll c1590tlr
noncomputable def c1590trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8fccdff3343ccdc3334cccdf33373ccd
noncomputable def c1590trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333080cc2c3308c0c23000800c2c030bc0c2
noncomputable def c1590trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1590trll c1590trlr
noncomputable def c1590trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc38330eccc38030e0003b000e0c03b030e
noncomputable def c1590trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cc0cf3333ccc0f3000ccc033003cfc0f3
noncomputable def c1590trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1590trrl c1590trrr
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1590t⟩
theorem c1590tlll_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlll.values = true := by
  decide +kernel
theorem c1590tllr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tllr.values = true := by
  decide +kernel
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c1590tlll c1590tllr (by decide +kernel) c1590tlll_closed c1590tllr_closed
theorem c1590tlrl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlrl.values = true := by
  decide +kernel
theorem c1590tlrr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlrr.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c1590tlrl c1590tlrr (by decide +kernel) c1590tlrl_closed c1590tlrr_closed
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trll_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trll.values = true := by
  decide +kernel
theorem c1590trlr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trlr.values = true := by
  decide +kernel
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1590trll c1590trlr (by decide +kernel) c1590trll_closed c1590trlr_closed
theorem c1590trrl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trrl.values = true := by
  decide +kernel
theorem c1590trrr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trrr.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1590trrl c1590trrr (by decide +kernel) c1590trrl_closed c1590trrr_closed
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 717813277
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf100337300cccc3000f100cc03330000c03030cc0c33330
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc330e300ccc0f330308ccc203334cccd30008300e
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 717973277
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa601e91700550e8ec4c01554a3b130aa9d28e45c0001abb8600002d28eba800000000600aa380001800000ebb8600002807aba8
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5552947352aa74a41a84aa9807473501543a51cd40550003d1d0001770ca0400051d771500003d5dc54aa980706a1
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ab14a520e95340e9483a2ab03a520e9534529483a000aebb9438002eaee50e01543a41b8405552906e1000a0001438aac007483a
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550f579bb54d0000e1a805500003830155475e6ecaa6d294a422a9a01d2908aa68e94a4254da3a52909536d294a42
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457738758722) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732781168437) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e87abd1d7a5283a5003a6aee75dd4a380018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457738758722) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732781168437) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 718133277
noncomputable def c1593tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f31700000a647cc5c00032990000500381d303172800e074c0c89b0000d9500000207520c00f31700000a0c0000000000c0053090000030028c2400000c00c89b00001918
noncomputable def c1593tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7df303660762173cc0d981d8815f3036607620f7cc0d981d883df3006607621f7cc01981d88005300660762173cc01981d8815f3006607620014c0d981d88
noncomputable def c1593tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91358253025908) c1593tlll c1593tllr
noncomputable def c1593tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x15f66075f315cf7d981d7cc5f3170e074f2900015981d7cc4c5cf66075f315ca300003809453170e074f2900001d483140400000e0752150053000038094f3170e074f29
noncomputable def c1593tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1400003038f3220036606d7cc8800d981b4c5ca000006023cc88001981b5f3220006606d3df7d981d7cc5f7df66075f3114c88001981b453220036606d
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96617001082673) c1593tlrl c1593tlrr
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1593tll c1593tlr
noncomputable def c1593trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x57cc0064225e3df3001908979f3170035102a005300190897973cc0064225e7cc5c000640a853170035102a000160752303853170001902a3cc5c000640a8f3170035102a
noncomputable def c1593trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3df7c066031d8015f01980c765cf7c066031d857df01980c763df3035108979f7cc0d44225e005303510897973cc0d44225e15f3035108978c5cf00380c76
noncomputable def c1593trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 553930528662110) c1593trll c1593trlr
noncomputable def c1593trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf32200019b437cc8800066d0c014c000009035ca300000240c532200019b433df7c366031d9f7df0d980c760057c366031d973df0d980c7615f7c366031d8c5ca0000d482
noncomputable def c1593trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7df3000d95e0df7cc0006578315f3000d95e0cf7cc003657835cf3000035e0c57cc000657833cc8800d46d0df32200351b4300530381d5d2cf7cc00065783
noncomputable def c1593trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91405497473859) c1593trrl c1593trrr
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 554012153220214) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217471374068750) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x36600198000e00e07400d90006400d481d4800060000c0000), (unpackWindows 21 3 6 0x1f3223cc8853227df7cf7df15f7d73df0057df3173cc5c53173173df7cc3df3057cc5cf31728c00530c5ca000140000), c1593t⟩
theorem c1593tlll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlll.values = true := by
  decide +kernel
theorem c1593tllr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tllr.values = true := by
  decide +kernel
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91358253025908) c1593tlll c1593tllr (by decide +kernel) c1593tlll_closed c1593tllr_closed
theorem c1593tlrl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlrl.values = true := by
  decide +kernel
theorem c1593tlrr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlrr.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96617001082673) c1593tlrl c1593tlrr (by decide +kernel) c1593tlrl_closed c1593tlrr_closed
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trll.values = true := by
  decide +kernel
theorem c1593trlr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trlr.values = true := by
  decide +kernel
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 553930528662110) c1593trll c1593trlr (by decide +kernel) c1593trll_closed c1593trlr_closed
theorem c1593trrl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trrl.values = true := by
  decide +kernel
theorem c1593trrr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trrr.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91405497473859) c1593trrl c1593trrr (by decide +kernel) c1593trrl_closed c1593trrr_closed
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 554012153220214) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217471374068750) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 718293277
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15368eb5ac054da000eb00aa68075ac02a9a3ad6b00002807aba800000000600aa380001800001abb8600002d6baba8
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57577150000000ca040005dc328100003d5dc54aa9807a45c54db5ad6b000550ebac4c01555aeb130aa9d6ba45c
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731980192448) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15340eb586a000babb9439534000386a2ab001d61a8aa9d6b5d352aa601d74d40550eb5d3501555ad74d4002800050e
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5556b06e301543d5e6ec05557579bb01543ac1b8caa980706a354d15ad61a8aac56b586a01540000e0caa9d6b06a3
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733381089386) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817029405) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5d007aaeae3d5eb5a8eb500ebabb80018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731980192448) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733381089386) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817029405) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 718613277
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337330c003c40cf10ccc33330000c3303000cc3300c
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf30cc38c033303ccccf233334c032303c8300e
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 718773277
noncomputable def c1596tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c1596tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc3030cc0cf3033300cc0030c00cf00300c0c
noncomputable def c1596tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c1596tlll c1596tllr
noncomputable def c1596tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43031cc0c7f031ccc30f30c30c33c30c0cc33f30c
noncomputable def c1596tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4ccf10c3c40cf1c33c7ccf1
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1596tlrl c1596tlrr
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c1596tll c1596tlr
noncomputable def c1596trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3370ccd33337cccd30337c0cdcc034330dccc340ccd
noncomputable def c1596trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303323c0cbf03200ccb00323f337fccd000c8c032
noncomputable def c1596trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1596trll c1596trlr
noncomputable def c1596trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e333cbccf20c0380cf2c03c8c0f2f03cb0cf2
noncomputable def c1596trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3303cfc0f3333ccc033ccc38f30efcc3bc033
noncomputable def c1596trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1596trrl c1596trrr
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1596t⟩
theorem c1596tlll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlll.values = true := by
  decide +kernel
theorem c1596tllr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tllr.values = true := by
  decide +kernel
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c1596tlll c1596tllr (by decide +kernel) c1596tlll_closed c1596tllr_closed
theorem c1596tlrl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlrl.values = true := by
  decide +kernel
theorem c1596tlrr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlrr.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1596tlrl c1596tlrr (by decide +kernel) c1596tlrl_closed c1596tlrr_closed
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trll.values = true := by
  decide +kernel
theorem c1596trlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trlr.values = true := by
  decide +kernel
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1596trll c1596trlr (by decide +kernel) c1596trll_closed c1596trlr_closed
theorem c1596trrl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trrl.values = true := by
  decide +kernel
theorem c1596trrr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trrr.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1596trrl c1596trrr (by decide +kernel) c1596trrl_closed c1596trrr_closed
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 718933277
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd003c40cf1303373330cc0300330000c330300ccc3330c
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30cc3b330e300ccccf20c03bf032cc0c8f032303cb300e
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 719413277
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1570ca040000ed57152aa601d9150aa9c5b64540000000ca04aa9c5b16a0000a01daaa00005aae18000000000600aa380001802aa601c5a80002c5b6aa8
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550ed59bb0154db566ed5340e2d8da54d0d8b63680550000383000a0001438002daae50e0154000ec740550e2db4d0154d8b6d3553400038da
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57497365) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x116d803b36d51dab16c4038daae6c5a38b40018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57497365) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 719893277
noncomputable def c1599tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c1599tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30cfcc33c30c0cc33330c00c33030ccc030f00cfc030c30c
noncomputable def c1599tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1599tlll c1599tllr
noncomputable def c1599tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c7fccc003c700f10f3333ccccc330f0ccfc330fccc
noncomputable def c1599tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333700cd30337c0cd3f3c7fcf1f33c43cf1cf3c400cd
noncomputable def c1599tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1599tlrl c1599tlrr
noncomputable def c1599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1599tll c1599tlr
noncomputable def c1599trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2303c8c032f00c800f2cf334fccd33337cccd0f337fccd
noncomputable def c1599trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38300e30c3bc30ef33c8c00e033cb0cf2333cbc00e
noncomputable def c1599trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1599trll c1599trlr
noncomputable def c1599trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc0f30c3cf30f3300cf00f33cc3bf30ec00ccc0f3
noncomputable def c1599trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3c0fccc3f3333cfccf300fcfc3f3
noncomputable def c1599trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1599trrl c1599trrr
noncomputable def c1599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1599trl c1599trr
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1599t⟩
theorem c1599tlll_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tlll.values = true := by
  decide +kernel
theorem c1599tllr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tllr.values = true := by
  decide +kernel
theorem c1599tll_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1599tlll c1599tllr (by decide +kernel) c1599tlll_closed c1599tllr_closed
theorem c1599tlrl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tlrl.values = true := by
  decide +kernel
theorem c1599tlrr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tlrr.values = true := by
  decide +kernel
theorem c1599tlr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1599tlrl c1599tlrr (by decide +kernel) c1599tlrl_closed c1599tlrr_closed
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1599tll c1599tlr (by decide +kernel) c1599tll_closed c1599tlr_closed
theorem c1599trll_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599trll.values = true := by
  decide +kernel
theorem c1599trlr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599trlr.values = true := by
  decide +kernel
theorem c1599trl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1599trll c1599trlr (by decide +kernel) c1599trll_closed c1599trlr_closed
theorem c1599trrl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599trrl.values = true := by
  decide +kernel
theorem c1599trrr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599trrr.values = true := by
  decide +kernel
theorem c1599trr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1599trrl c1599trrr (by decide +kernel) c1599trrl_closed c1599trrr_closed
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1599trl c1599trr (by decide +kernel) c1599trl_closed c1599trr_closed
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 716853297
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7300cccc303330000c3303000cc33330
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc300e303340ccd33334330e
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 716853337
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccc30f0cfc33c0c003300c303030c
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337cf103c70f133c40cd
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cff0e303bc0e3c3b033
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
