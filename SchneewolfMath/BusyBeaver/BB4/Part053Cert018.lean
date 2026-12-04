import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c1525M : Machine 4 := unpackMachine4 16576693227
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f310cc703130c7331fc3330c3c330c000000c00c30031
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3fff3cf03fcfffcc2c0cfc02f334c023308cf3
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 16576693267
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd300b03130c4ccd3c33f0c000030ccc30031
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33cfcf3030b0c2c0cc03f
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16576693327
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c08fcd3008031000030c3337033
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 16576693347
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c08fcd3008031000030c3337033
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 16576693367
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330008c023c08ccd000030c00c4fcd
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcf3f33fcf0f30ccf33303cccf3
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 16576693387
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc023c08ccd000030c00c4fcd
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcccf3cccc0f3c3cc3f3
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 16576693427
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3430d333433c0000cc03f00031
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f33c0b033cccccf3
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 16576693467
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd300b03130c4ccd3cf3f3c000033cccf0031
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33cfcf3330bcc2c0cf03f
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 16576701207
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c08fcd300830d00000313337033
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 16579909207
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc023334f31fcc7ccd0cc703130c70c000000c000c7331
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3fff3cf03fcffff0ec0cf30ef30830e3c38cf3
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 16595909207
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f30c38c023c08ccd00000313f37033
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 16579917207
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcf13337ccd30c7c31000300000c4cf1
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff3cc33ff03b03333ccf3f
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 16611917207
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008ccd3037c0df337c3133c40310003c0030c7cf1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3cfff3f0ffcc3ff0ffcf3c0cccf300fc33f
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 16576733227
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f00b033f3cfcfdf0c4cfd00c4000c003c0c30c4c02
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 16576733247
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccf3f3cf3ff3008cfdf3f40310003c0cc0c7033
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 16576733287
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffcfd30080310003c0c33f7033
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 16576733327
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc02c0cccf3f030031000000c3030cfd
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 16576733387
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f33cfcf3f0ffc02f3f4c02f0c4000f03003133f7033
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 16576733447
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff3008cfdf3f40310003c3cf0c7c02
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 16576733467
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30fffcfd30080310003c3c33f7c02
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 16576733487
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f0f4cfdf3f40310003c00f0f0c3d
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 16576733527
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0fc0ff03c3cf3003c00003c0033033c0
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3130f4331ccc4f3100c7031cff0ffcfff0c31
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023308ffdfff4c02fcf4cfd0cf733d3cf7cfd
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff33cfcf33f0bfc2c0cf03f
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 16576741207
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff3008cfdf3f7c310000031f0f7c02
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 16579949207
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f03b033f3ccc0233f7cfd30c4000c000031f0c7c02
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 16611949207
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f0fb033f3ccc0233f7cfd30f4000f000031f0f7c02
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 16576757207
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf3f3cc3fff00bcfd300bc31000003133f7033
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 16576773227
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc02c0cccf30f30031000000c0330cfd
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 16576773287
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4cfd00c703130c73cc3f330cc00000cc0f33fcc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcfffcf300ff033300bc0233cc0ff
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 16576773327
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf33008cfd3ff43cc000030000c4f02
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 16576773367
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ffc0cc0f333ccffd300803100003cc33f4302
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 16576773387
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc023c08cfd00003cc00c4ffd
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcccf3cccc0f3c3cc3f3
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 16576773427
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcf30ffcfff300b033f0f4cfdf3f4cf3
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 16576773487
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4031f0c7c3d0ff0ffc0000cfcf3f3ffc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3cfc3ff00b03333cccff
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 16576773567
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff03330083c233ccc3d33f43fc00000fc00c4ffd
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 16595989207
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf33c08ffd3008031000030033f43ce
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 17859845247
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4c02000300c00c4cce
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 17859845447
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffccce300bc02c0c4000c0f003130c7cce
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 17863053207
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc034c020000031c0c4cce
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 17863093207
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccec0cccf3003700d0000c0000c4c02
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 17863133207
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff333b03333cc03dc0f40310000c00c0c4c02
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 17863173207
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00830c230cf4c03d00cf43002000c43cc0cf30330c00000030c0033000331
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff30ffcc03f0c3cf30f330cfc3ccecf33830ce0f30b3cc2cc338c033
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 17875845327
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33f38f023338031000030c300b033
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 17875845347
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33f38f023338031000030c300b033
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 17875845367
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c08cce3f38002000030c00c4c02
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcf3f33fcf0f30ccf33303cccf3
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 17875845547
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e3008f023038031000003c0cf00f1
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f33f3b033cccccf3
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 17875845567
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3f08c0ec308f020308cc2c0c733c00c703c000003c0cf0c02
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccff03f0cff0ff3fcccf3cfcf3333f3b033c3cc03f
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 17879093207
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33f38f02333830d0000031300b033
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 17879173207
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30b30c230cf43002cc008003100cc43cc0000000cc0cf300033d
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ffcc3ccc03f30cff3cce300cf30cecf30830ce0f33830f3
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 17891845227
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f3fb033f3cfc02f0c4c0200c4000c003c0c30c4cfe
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 17891845247
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccf3f3cf3fff3f8c0233f80310003c0cc0c7033
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 17891845287
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffccfef3f80310003c0c300b033
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 17891845327
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfec0cccf3f030031000000c3030c02
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 17891845387
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fccf3f3cfc3ff3fbc0233f80310003c0c300b033
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 17891845447
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff33f8c02f0080310003c3cf0c7cfe
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 17891845467
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30fffc0233f80310003c3c300bcfe
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 17891845567
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccc020003c3c00c4cfe
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 17895053207
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f3fb033f3cfc02f034c0230c4000c000031f0c4cfe
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 17895133207
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff33fbc3d30080310003c0030f7cfe
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 17907845267
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f30c0ccf033003cc00f00c3c000000c0c0f0303c3c0
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc43f31cfcc4ff313ccc7f331000c43331cccc40f31
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fb003ecc0f800fe0cf08f3c2cc008f0c2fc30bf3c2
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fffc0ff00ffcc3ffcc3cfc03fcc3f8c0330c3ccc0ff
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 17907845327
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf333f8c023c083cc000030000c4ffe
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 17907845347
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc7c3cc000c403cc00000c0ccf0330c3cc
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008ff31ffcc43f313ccc7f33103cc73f31
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fb303e0c3f8f3c23c30bf0c20cf0bf3c2
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ffc03ff30ffcc0ff0c3cf30f3f00ffc0ff
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 17907845367
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ffc0cc0f333cc30233f803100003cc3008ffe
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 17907845547
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffec0cccf30fc4c0200003fc00c4cfe
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 17907845567
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff03333f8ffe33ccc020f083fc00000fc00c4c3e
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 17911093207
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf333f8c023c0803100003000f34ffe
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 17911173207
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc40f310ff033fc0000c433c0ccf003cc0000000cc0cf3000fc0
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30b30c233ff43002cc008ccfd00ff4cf3d30cf40f3d303f4c3fd
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fb3cfecfcf830fecc3fb3fc2cc0fb33c2cf30833c20ff0b333e
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff303fcccff00ffcc03f30cfc30f3cfff8c033cc3cccf3f
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 21696653207
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340310cc43c000000c03300fc0
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33308fc2c0cf03f
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 21703061207
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc70f3133cc700313ff00003103cc43fc0c3f00cfc03cf0000000cf0333c003f033fc0
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0fc373f0dc3c34c00d03c34cf0d000370ff133fc4c3f100fc703f103fc7000d
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cecff08ffc23cf0833c2ccf083fc233f340fcdc3f3703cd3033403cd30f343002
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccfffc0fffc0ff00ffcc3ffcc3ccc0330c3cc3fce0cf3b33cecff38c0ff
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 21706261207
noncomputable def c1593tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0c3f00cfc00ff00f3c00000033c0ccf000fc0
noncomputable def c1593tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f10fcc73f3100fc70f31000c7003103cc4cf31
noncomputable def c1593tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65472) c1593tlll c1593tllr
noncomputable def c1593tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x233c343f0dcfc340f0d03fc70ff133fc70f0d
noncomputable def c1593tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ecff08ffc200038f3c20c00833c2ccf083fc2
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1593tlrl c1593tlrr
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1593tll c1593tlr
noncomputable def c1593trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce00f3b03ce30f3830ce0033b00ce3033b30ce
noncomputable def c1593trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3000ccc033003cc3fce03f3b0fce33f3b3fce
noncomputable def c1593trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1593trll c1593trlr
noncomputable def c1593trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3fcccff30ffccc3f3cc3cc03f3c0fcc0ff3
noncomputable def c1593trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c1593trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c1593trrl c1593trrr
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1593t⟩
theorem c1593tlll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlll.values = true := by
  decide +kernel
theorem c1593tllr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tllr.values = true := by
  decide +kernel
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65472) c1593tlll c1593tllr (by decide +kernel) c1593tlll_closed c1593tllr_closed
theorem c1593tlrl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlrl.values = true := by
  decide +kernel
theorem c1593tlrr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlrr.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1593tlrl c1593tlrr (by decide +kernel) c1593tlrl_closed c1593tlrr_closed
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trll.values = true := by
  decide +kernel
theorem c1593trlr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trlr.values = true := by
  decide +kernel
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1593trll c1593trlr (by decide +kernel) c1593trll_closed c1593trlr_closed
theorem c1593trrl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trrl.values = true := by
  decide +kernel
theorem c1593trrr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trrr.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c1593trrl c1593trrr (by decide +kernel) c1593trrl_closed c1593trrr_closed
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 21709461207
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f10fc430d3f000310000cc00f00331
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0333f08c0e3338cf3
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 21719061207
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d30080f10fc400d3f000310000cc00f00331
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0333f08c0e3338cf3
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 21722261207
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc433103c4fc00000cc00f00031
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3800e3038cc20008c023c08fc2
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf0333338fce00cc333
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0fcf3f33fcf33f
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 21725461207
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e3308fc230083f10c34f020cc4fc000c4cc000000c00f000f1
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff0cfc03fc0ff33fcfcf0f333cf0333338fceccccff3
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 21735061207
noncomputable def c1598tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff030fc033f03cfc03cf03f3c00000033c0ccf000fc0
noncomputable def c1598tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3103cc70f3133cc700313ff03ffc0000c7c031
noncomputable def c1598tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c1598tlll c1598tllr
noncomputable def c1598tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc7c3f103fc70ff100fc703f1cfcc4ff31ffcc4c3f1
noncomputable def c1598tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0dc3c34cf0df3c34f00d00037000df00340f0d
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1598tlrl c1598tlrr
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1598tll c1598tlr
noncomputable def c1598trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3403cdc0f37c3cdc0337c0cd3fc37ff0d00334f0cd
noncomputable def c1598trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c20cf0b33c23cf083002c3f37cfcd3ff373002
noncomputable def c1598trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1598trll c1598trlr
noncomputable def c1598trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cf33fe0fffb3ffe0c3fb30fecff08ffc2fff0833fe
noncomputable def c1598trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff30fffc3ff33ffc03ffcc3ccc0fff03ff03ff
noncomputable def c1598trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1598trrl c1598trrr
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1598t⟩
theorem c1598tlll_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlll.values = true := by
  decide +kernel
theorem c1598tllr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tllr.values = true := by
  decide +kernel
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c1598tlll c1598tllr (by decide +kernel) c1598tlll_closed c1598tllr_closed
theorem c1598tlrl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlrl.values = true := by
  decide +kernel
theorem c1598tlrr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlrr.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1598tlrl c1598tlrr (by decide +kernel) c1598tlrl_closed c1598tlrr_closed
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trll_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trll.values = true := by
  decide +kernel
theorem c1598trlr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trlr.values = true := by
  decide +kernel
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1598trll c1598trlr (by decide +kernel) c1598trll_closed c1598trlr_closed
theorem c1598trrl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trrl.values = true := by
  decide +kernel
theorem c1598trrr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trrr.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1598trrl c1598trrr (by decide +kernel) c1598trrl_closed c1598trrr_closed
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 21751061207
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3343cd0fc400d0c340310cc43c00000cc03f000f1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff33f8ffe3308fc230fb033
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 21754261207
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33083c20fc430d30080310cc43c00000cc03f000f1
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcffec0cccfe30f80fe0ff8cf3
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 21757461207
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0233080f10fc430d3f000310000cc00f00331
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf330f8cfe3ffb03f
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 21696669207
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3083310c34c020f00fc000000c03300031
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff33cc03f0f08fc2c0cf03f
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 21696677207
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20cc430d3008fc00000cc00f00031
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f3c0cc0f333cf03f
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 21696693207
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f0830d3008f023f000310000cc00f00331
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ffcfccff3cccf0f333cf03f
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 21696701207
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f0830d3008f023f000310000cc00f00331
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ffcfccff3cccf0f333cf03f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 21696709207
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc200ccf020008c0233080310cc43c00000cc03f0030d
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff33f3fcf03fc3fccf30fcc0f30ccf333c3cf3f3
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 21696717207
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f080333008f0233080310cc43c00000cc03f0030d
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21696733207
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf33f0b033c0fcc020cc433d3f0000033003c000c4cc2
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 21722341207
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0cc4cf13fc4fc00000cc00f00031
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef038fc23008f02330800e
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf033f33bfce00cc333
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0fcf3f33fcf33f
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 21754341207
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f08c023fc433d33080310cc43c00000cc03f00cf1
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ffffec0cc3fe33fbcfe3ff8cf3
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 21696749207
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf33f0b033c0fcc020cc433d3f0000033003c000c4cc2
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 21696757207
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083310cf4fc00000cc00f00031
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcff33f0b03333cf03f
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 21696773207
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233083310cf4c020f00fc000000c03300031
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 21703181207
noncomputable def c1614tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc430f1fff000031f00c43fc0cff0333c00000033c003f00ffc0
noncomputable def c1614tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc733f100fc4c3f1f0fc73cf13f3c40cf13c3c7f0f10f3c7fcf1
noncomputable def c1614tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1614tlll c1614tllr
noncomputable def c1614tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf4cf3dfffc4c03df00f43ff1cffc4cff1fcfc40ff1f3fc4fff1
noncomputable def c1614tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfdcf3f40cfd333f7ccfdffcf4c0fd0fcf73f3d3fcf7c0fd
noncomputable def c1614tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c1614tlrl c1614tlrr
noncomputable def c1614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1614tll c1614tlr
noncomputable def c1614trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ff43ffdfcff40ffd33ff433fdccff4c3fdff3f403fdf0ff4f3fd
noncomputable def c1614trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0effc38f00efc0383f0ecc00833c23fff7fffd0c0083fc2
noncomputable def c1614trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1614trll c1614trlr
noncomputable def c1614trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf383fce0cf3b33ce3cf3b3cce3f33bf0cecc338f0ce0f33bfcce
noncomputable def c1614trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3ff33ffcccff00ffcc3ff0c3cf30f33ff3bffce300ccc0ff
noncomputable def c1614trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1614trrl c1614trrr
noncomputable def c1614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1614trl c1614trr
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c1614t⟩
theorem c1614tlll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlll.values = true := by
  decide +kernel
theorem c1614tllr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tllr.values = true := by
  decide +kernel
theorem c1614tll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1614tlll c1614tllr (by decide +kernel) c1614tlll_closed c1614tllr_closed
theorem c1614tlrl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlrl.values = true := by
  decide +kernel
theorem c1614tlrr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlrr.values = true := by
  decide +kernel
theorem c1614tlr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c1614tlrl c1614tlrr (by decide +kernel) c1614tlrl_closed c1614tlrr_closed
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1614tll c1614tlr (by decide +kernel) c1614tll_closed c1614tlr_closed
theorem c1614trll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trll.values = true := by
  decide +kernel
theorem c1614trlr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trlr.values = true := by
  decide +kernel
theorem c1614trl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1614trll c1614trlr (by decide +kernel) c1614trll_closed c1614trlr_closed
theorem c1614trrl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trrl.values = true := by
  decide +kernel
theorem c1614trrr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trrr.values = true := by
  decide +kernel
theorem c1614trr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1614trrl c1614trrr (by decide +kernel) c1614trrl_closed c1614trrr_closed
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1614trl c1614trr (by decide +kernel) c1614trl_closed c1614trr_closed
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
