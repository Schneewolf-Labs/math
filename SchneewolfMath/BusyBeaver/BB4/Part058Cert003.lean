import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c433M : Machine 4 := unpackMachine4 4993837287
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dfc030003100034300c0000030003c000f00c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf000ccc033f00ccf0f20c0c800f20c3cbf0f2
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 4993837327
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8c0c00c7c000000c00003000d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 4993837347
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c003030c0d
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 4993837387
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c003030c0d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4993837427
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c0030f0c0d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 4993837527
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0f00c3c0000c00f003c3c
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0f233c8ff2303403200c43310034c32
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4993837547
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310037cc030f0f3c3c03f000000c00f000cc0
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333003cf3203c803300c8c320c34f0d0334332
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 5057837207
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc00f30c803303cc00d3037c000000c0000c4032
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 5505837207
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c800300c4000f000c0d
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 5633837207
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 6145837247
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc40031f00c40331f0300f00c00000f00000303f00c
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c0033c00cc000fcc0c830f20c037300d0c0cbf0f2
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 6145837467
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d30340310cc7c0df0f0cc0f303f000003c000303f3c
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f333c0cc333003ccf2f3c8f3230cbc32fcc8033
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 6145837547
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037ffc00c43310f03c3c0003c000303cfc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003cff23f34c3233c8033
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 6213037207
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f133c7cf100c4c310003000f003c31
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cc00f303fc0e30cbc323038033
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 6216237207
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f30c8c0e00cc0f1c3c40310003c00c0c4c0d
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 6245037207
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8c3e00cc0f10003c0000c4c0d
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 6248237207
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf13037c310003c0000c40f1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c033f0c8c3ef0fb033
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 6251437207
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf130340f10003c0000c4cf1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c033f0c8c3ef0fb033
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 6273837227
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034c31f0c4c0d3033c0c0003000f000031
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cc00f303fcf2f0c80f233c8033
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 6273837247
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f03cb0f200cf0313034c0c0003c0000c4c32
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 6273837287
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333cbcf2c0ccc323037c0df030000f000c0c00c40f2
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 6273837327
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203c803330300310003c000030c0d
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 6273837347
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203c803300c400d0003c003030c0d
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 6273837387
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f200cc0310003c003030c0d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 6273837427
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f200cc0310003c0030f0c0d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 6273837447
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c0df037c3c0003c0030f0031
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03303c8cf2f3cb033
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 6273837467
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c0df037c3c0003c0030f0031
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03303c8cf2f3cb033
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 6273837527
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c8ff200ccc3200c433130340f2
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 6273837547
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccf320334c3203c8c0d3cf0031f300000f003f0030f0f0d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 6273837587
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c0d0003c0030f0c32
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 7681837207
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c800f00c4000f000c0d
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 8961837207
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c800f00c4000f000c0d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 10305837207
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 10369837207
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 10433837207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 10497837207
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 10625837207
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 10689837207
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 10753837207
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 10817837207
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 10945837207
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c803300c400d0000c00f000c0d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 11029037207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c00330003cf032000c8303200038300d0c0c4000dfc00000000c000f000000c4f00d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 11064237207
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03fc000cc00f300fc0003c000000030003c000fc00
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf034300d3c0340c0d003c430f1000c430310f0c4000d
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc80c320f0c8fc32000c830323cc3400cd0c334f032
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c000f0c03c3c0f3f0f800330c0f8f03e0f0f80333
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 11070637207
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc034303100037f0000000030003c0000031
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c00f30003c003e000c830323c0c80033
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 11073837207
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c803300c400d0000c00f000c0d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 11137837207
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0330003c30330c0c800333c0cc000d0c034f000000003000000c40032
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 11265837287
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c03cc00ff00003003c000000030003c000fc00
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd3fc30003100cc4fc0c3cf00ffc03c030f30c
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0c830f20f3c800320f034330d0fc343032
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0fcfcff30003fc0f3f30cfc333f3ccfccf3
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 11265837327
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf200cc0320034c0d30c80313033c0c03000003003c000030331
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 11265837347
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f30c8c0d00c8cf20cc7c0c00c7c000000c00030000d
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 11265837527
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc03003c00000c00f003c3c
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf23fc8033303403200c43310034c32
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 11265837547
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7cc0f0f3f3c3c03f000000c00f0000c0
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf200cc00f00c8c323034f0d3334f32
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 11333037207
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c3103c400df00003100030003000c31
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f0038c0e00c8c32f0cbc0e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 11336237207
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c00330003f3032000c830320c038300d003c4000d000c400000c000f000300c7300d
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 11352237207
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3230380f10037c000000c0000c4c0d
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 11365037207
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3230f80f10037c000000c0000c4c0d
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 11368237207
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f10034c0d00c4c310000c00f003c31
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303cc3e30cbc3200fbc3e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 11371437207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320034c0df0340310000c00f0000f1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc3ef0c803e30f8033
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 11393837247
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c00330003f3032000c83032003c8300d300c4000d0c03000000c000f000000c7300d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 11393837287
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dfc030003100034300c0000030003c000f00c
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf000ccc033f00ccf0f20c0c800f20c3cbf0f2
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 11393837327
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8c0c00c7c000000c00003000d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 11393837347
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c003030c0d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 11393837387
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c003030c0d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 11393837427
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3203c80310037c000000c0030f0c0d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 11393837527
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0f00c3c0000c00f003c3c
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0f233c8ff2303403200c43310034c32
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 11393837547
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c3c3cf00313c03f000000c00f003cc0
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c80330cccc323c340cd00c8f32
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 11393837587
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310037cc030f0f3c3c03f000000c00f000cc0
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f30c83320c34f0d00c8f32
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 11457837207
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc00f30c803303cc00d3037c000000c0000c4032
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 11905837207
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c800300c4000f000c0d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 12033837207
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 12545837247
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cc0c330f00c3f03000cc3cc0000c000000f0003f000f0c0
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc037000d30034300d00cc7c331000c7c031f30c4000d
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c32cccc83032cc0c83c32cf034330dc3034cc0d0f037330d
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf303c000ff003c0c0f0c0cf3033cc3c80033f00ccf033
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 12545837447
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303ccf230cbc3200ccc0df0c4331f0f0000f0000c000c7c0d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 12545837467
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33c8c32f0c803330340310cc40c00003c00f0f3c0d
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 12545837547
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f0f3f3c00c40c00003c00fc03cc0
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c033003cf323c34ccd30c8cf2
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 12613037207
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0e30cbc3200ccc0df0c40f100c4000c003c0030c7c0d
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 12616237207
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd00334300dcc034c0cd033c400f1303c4003100000f000300c4ccf1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c3333cc0cc0333ccccf330e000cf300ecc0c8300e0cc383033
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 12645037207
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8c3e00cc0f10003c0000c4c0d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 12648237207
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3230f800ff0340f130340310003c00f0c4c32
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 12651437207
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c033f0c8c3e003cc0df0340310003c0003c4c32
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 12673837227
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c0f230cbc3200ccc0d30c7c313030000c003c0000c7c0d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 12673837287
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333cbcf2c0ccc323037c0df030000f000c0c00c40f2
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 12673837327
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203c803330300310003c000030c0d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 12673837347
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203c803300c400d0003c003030c0d
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 12673837387
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f200cc0310003c003030c0d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 12673837427
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f200cc0310003c0030f0c0d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 12673837447
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3203c800ff037c313034c3c0003c0000c4c32
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 12673837467
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c033f0c80f2003cc0df034c3c0003c0000c4c32
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 12673837527
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c8ff200ccc3200c433130340f2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 12673837547
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccf320334c3203c8c0d3cf0031f300000f003f0030f0f0d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 12673837587
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c333003c0f230c8f3200ccc0d3cf0031f300000f003f0030f0f0d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 14465837207
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c32000c0310000c00f00000d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 14593837207
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03230c800300c400d0000c00f000c0d
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 15105837247
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03c030f3000cc033300003003c00cf00330000000030003c000fc00
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0034c00d00cc7c331000340031f00c430cc00333c0cccc333cc31
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320f0cb330dcf034330d0c0c8cc0df30340c0d0c037300dc30343c0d
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffcc3f3c0cc003ff00ffc0330c0cf30f2cccc830f2000cf3033
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 15105837447
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c7c310cc40c00000c00f003c3c
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccf2f034c32f0c8033
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 15105837467
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340310cc40c00000c00f003c3c
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccf2f034c32f0c8033
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 15105837547
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c00c4cc0f303c3c3c03f000000c00f0000c0
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3233c80333c34ccd0034c0d0c34c32
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 15173037207
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd30c7c3103c7c0000030003000031
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0ef034c32f0c8033
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 15176237207
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30337300d00334c00d333c4000d0c034c0f1300c400f13c00000000c0033000000c40cf1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fccccc003f00ccc3033cc0cc3333ccc3b300e0cc3b30323333430320c0380033
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 15182637207
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c7cf100340310000c00f0000f1
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc03330c8c0ef03b033
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 15205037207
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d30c8c3e00c40f10000c00f00000d
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 15208237207
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc3e30cbc3200ccc0d03c400d00c40003003c00f0c7c0d
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 15211437207
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f30f8c32f0c803330340f10037c000000c0000c7c0d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 15214637207
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303430d03c7fc000c400df303f003303c000000c003c00fc0
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cffcf3f0cff33ffccc3e3cf8c323334fcd3cc8033
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 15233837227
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c4c31f0c7c0000030003000c0c
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0f2f034c32f0c8033
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 15233837287
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00c400d3034c0c0000c00f003c0c
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc03303c8cf2f3cb033
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 15233837327
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f3034c3203c8c0c00c7c000000c00003000d
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 15233837347
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d30c80f230300310000c00f00000d
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 15233837387
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d30c80f230300310000c00f00000d
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 15233837427
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d30c80f230f00310000c00f00000d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 15233837447
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0f230cbc3200ccc0df0c400d30f00003003c0000c7c0d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 15233837467
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03c8c32f0c803330340310037c000000c0030f3c0d
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15233837527
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0f00c3c0000c00f003c3c
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf23fc80333034c3200c433100340f2
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 15233837547
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f300c3c3cf0f000000c00f003f00
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c80330cccc323034f0d0334f32
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15233837587
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff30c80f200cc0310037c000000c0030f0c0d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 15297837207
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f300fcc3200cc0f300c400d0000c00f000c0d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 15361837207
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30cbc3200ffc3130340310003c0030c7c0d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 16641837207
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c803f00c4000f000c0d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 18305837367
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00c8c32000c0310037c000000c000030c0d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 18453037207
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e300cc0d0003c0000c4c32
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 18945837247
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333cccc3f03000ccf033000c03c300fc0000000f0003cc00f00c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0373c0dcc0340c0dc3034000dc00340331f00c7cc31f0cc4300d
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc033cccc830f2cc3cb30320f0cb330dc0c34330d0c0cb3c32
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff30ff3333000ffc03f0f0cf3c33cc0cc0c33f30cc3333
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 18945837447
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230cc0310003c0003f0c0d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 19016237207
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd0c037300d00334c0f1033c4003100000f000300c4ccf1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f00ccc3333ccccf330e0c0cf300e0c0cb30320cc3b3033
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 19045037207
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333cccf3e30c8f3230f8c33
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 19048237207
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33430cd3c034fff10c037f00d033c7f0313c3c7f00000000f000000c4f3f1
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf83f3efc0cbffcd0c0cbf03e0ff37f3cd03f3433cdfc33403cd3cf34ffcd
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcc3ff30cfccf0f3fc3ccf3f303ccff03300ccc3033fcffbfffe3c0cc30f3
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3ccfff33f0fcfff03f00cfc303ffffcc003f3c0fc333f
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 19086637207
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce30ccc0d0003c0000c4c32
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 19093037207
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc03f0338c323cc8c333037cc000c43000003c00fc00f0d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 19112237207
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe30ccc0d0003c0000c4c32
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 19115437207
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8c32f0c8c0d0003c0000c7c0d
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc3303f8cfef3fbc33
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 19118637207
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfcfe30cc03f03fbc0d30c80310003c003034cfe
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 20609837227
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc300cc0f303300fc03c0000030000c000c0
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7ccc00c703103330cc0c3330cfc30ccc
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb30d3c37f0d3037c0dccc4f31fcc430d
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03f000f003fcc8cf2f3c8c03
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 20993837227
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaad570d0003eb9ae206c5a00014a311680005286c5a0001420003d5d2e2000000000400056800010000002d54400003cb9ae20
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe97347400000022810001aa88a040006aae9152b7c000ada0adf000ab68015a056bd5005c015af54000aad55d80b8f000ab68
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220039508) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa2d55a280003a483820001cd20e08002800068a015a015a3e405681568f9000a000b4d4ad8800ad352e22002b4d405c01568f9
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c015aac70001ae6900c000005aa97015a056ab1c00055d24032b620009b68ad8800a6da2e220029b680004b9a403
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716527242) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120966429) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x735c74b9ae6a5cd015a00b4ad545aad5d2d55c00280010000), (unpackWindows 6 3 5 0x5c17112b6202b40028000), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220039508) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716527242) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120966429) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 21249837227
noncomputable def c563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc300cc0f303300fc03c0000030000c000c0
noncomputable def c563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7ccc00c703103330cc0c3330cfc30ccc
noncomputable def c563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c563tll c563tlr
noncomputable def c563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb30d3c37f0d3037c0dccc4f31fcc430d
noncomputable def c563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3300ff03f00cf033fcc8cf2f3c8c33
noncomputable def c563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c563trl c563trr
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tll_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tll.values = true := by
  decide +kernel
theorem c563tlr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tlr.values = true := by
  decide +kernel
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c563tll c563tlr (by decide +kernel) c563tll_closed c563tlr_closed
theorem c563trl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trl.values = true := by
  decide +kernel
theorem c563trr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trr.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c563trl c563trr (by decide +kernel) c563trl_closed c563trr_closed
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 21633837227
noncomputable def c564tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b168b55528000f574b891b168000528c45a00014a1b16800050800000000400056800010000002d544000002b55c1c
noncomputable def c564tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15a056bd5007e6aaeb48015a016bd50f168b555386c5aad554a3116ab55528000aad570d0f16ab55538
noncomputable def c564tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373306041640) c564tlll c564tllr
noncomputable def c564tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18f000ab68000aad55d80adf0002b682b7c002ada005c555af540170056bd50056d55af540031556bd500002b55760
noncomputable def c564tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000b4d40006aae2810001aaba45400000022812b7daaaada018f6aaab682e3daaaada00006aa2281
noncomputable def c564tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 794300558184) c564tlrl c564tlrr
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222646612) c564tll c564tlr
noncomputable def c564trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5681568f92e23aaab4d4003d5d68f1015a015a3e4ad8eaaad350622002b4d4b88800ad3501e3aaab4d4188eaaad35
noncomputable def c564trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad55a28002800068a000a2d55a2805c55568f90170055a3e4056d5568f90031555a3e40003a49382
noncomputable def c564trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222628601) c564trll c564trlr
noncomputable def c564trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78eaae6da2b63aaa9b68188eaaa6da2e23aaa9b68188800a6da000aad55ae8ad880026da2b620029b68b88800a6da
noncomputable def c564trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x171556ab1c056d55aac70031556ab1c05c015aac70000016aa5c056815aac70030056ab1c003d55aac7
noncomputable def c564trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89990275) c564trrl c564trrr
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 682972858) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745311087925) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x155680ad005a56aa2d56ae96aaed55400280010000), (unpackWindows 10 3 5 0x5c00182e220c44ad880f1015a001c0028000), c564t⟩
theorem c564tlll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlll.values = true := by
  decide +kernel
theorem c564tllr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tllr.values = true := by
  decide +kernel
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373306041640) c564tlll c564tllr (by decide +kernel) c564tlll_closed c564tllr_closed
theorem c564tlrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrl.values = true := by
  decide +kernel
theorem c564tlrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrr.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 794300558184) c564tlrl c564tlrr (by decide +kernel) c564tlrl_closed c564tlrr_closed
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222646612) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trll.values = true := by
  decide +kernel
theorem c564trlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trlr.values = true := by
  decide +kernel
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222628601) c564trll c564trlr (by decide +kernel) c564trll_closed c564trlr_closed
theorem c564trrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrl.values = true := by
  decide +kernel
theorem c564trrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrr.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89990275) c564trrl c564trrr (by decide +kernel) c564trrl_closed c564trrr_closed
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 682972858) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745311087925) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 20481837247
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300df0cc4300df30c40031f00c403313c03000c03c300fc0000000f0003cc00fc0c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffcc3f000fc30f2cc3cbc03fcf0cb30320f0cb330dcf034330d0c0cb3332
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 20609837267
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c300f3000030330c0cf000fc000000330003c0033300
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3037c00d0c037300df30c403313f0300031f00c7c331
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0cb3032f30c83c32ccc37c032cf037c30d0cc343032
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3f000ffc03f030fcf003cccc830f2cc3c8fc03
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 20673837267
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00c003f0c0c8300df00c830f200cc4f00c000c4f00000003300000303c00d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 20737837267
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00016280005a22281000a000acb4abc0008b4d5e2600010200558056c4400000000400055800010000002b444000000002281
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5581167630000015a25d6ea00006232adc002296e8c300003032af0000a768c630000303618c0000c0dd460000303
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 682431882) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5615a200200010000), (unpackWindows 10 3 5 0xabc2dd42adcea30055d186618c63180028000), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 682431882) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 20865837267
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33100034300c3c03000313c00000c0000003000cc000000c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003000fc30f20000c3003300cbc032f0034300d000c83032
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 20929837267
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00c003f0c0c8300df00c830f200cc4f00c000c4f00000003300000303c00d
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 21377837267
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c0cff0330c0c8300df00c830f200cc4f00c000c4f00000003300000303c00d
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 21569837267
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1347c17092c015201428d1f2780d092c4d1e03424b1f27c17092c0000b834401347800030800000000400054800010000002834401f278000318
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28f91a0b83d2a68682e0f68f9000683d2a68001a0f64f91a0b83d000a682e094002ae0b82500000008a0400041a2281000a000a0964f9000683d
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22751414836) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28f91a0b7c22a68682df0a4f900067c2a3e40019f0a4f91a0b7c2000a2835228002ae0d48aa3e4b82e0f4a9a2e0b83d000a0001228a9a00027c2
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15305c174df27c1705cb4d1f05c172c05480d05d3000105c1a5df2780d05cba3e4b82df08a9a2e0b7c200000141a5d34780d05cb
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540789872578) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540789872701) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20b800d000a0b834506ae0b341600180010000), (unpackWindows 8 3 5 0x2a6947ca4f9268f7c9e02a40028000), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22751414836) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540789872578) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540789872701) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 20609837287
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da00001226d04800291d6aec293e900000000228100012788a040558052b3c5b56014acf005580001000000000040209380001000000293c400abb0a4fa40
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabb000284b6aec000a12dab68a4f5d200000149e5d76800527a7000a00016280028a4f58a015727d1b656d5c9f46d9b4120000e08ab68a4f5d2
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099181) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa4293c0010000), (unpackWindows 10 3 5 0x1abb15765da0d5b4ab6adab015768240028000), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099181) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 20673837287
noncomputable def c574tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030030c00030300c030300fc000cc00f0000000030000f000f300
noncomputable def c574tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cc30330fc0cff03000cc3c033f00c3c303f0c00c0303c0c
noncomputable def c574tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c574tlll c574tllr
noncomputable def c574tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3310ccc40331c0cc4c331fc33000310c33330cc3c3330031
noncomputable def c574tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0d00c340c0dc30343c0dc0034300d3ccc7f33100037300d
noncomputable def c574tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c574tlrl c574tlrr
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c574tll c574tlr
noncomputable def c574trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32c30c80032c00c83032ccc34f30d30c37c30d0cc37f30d
noncomputable def c574trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c000f30f23c3cbf0f2f0ccb00f200ccb033230cc830f2
noncomputable def c574trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c574trll c574trlr
noncomputable def c574trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc303f0c0f3c033f00ffc033300fcc03f000c0c03c300c3c03
noncomputable def c574trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0ffcc3f0f0ff3c3f030ff0c3fc00fcc03ff00fccc3f
noncomputable def c574trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c574trrl c574trrr
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c574t⟩
theorem c574tlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlll.values = true := by
  decide +kernel
theorem c574tllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllr.values = true := by
  decide +kernel
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c574tlll c574tllr (by decide +kernel) c574tlll_closed c574tllr_closed
theorem c574tlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrl.values = true := by
  decide +kernel
theorem c574tlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrr.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c574tlrl c574tlrr (by decide +kernel) c574tlrl_closed c574tlrr_closed
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trll.values = true := by
  decide +kernel
theorem c574trlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlr.values = true := by
  decide +kernel
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c574trll c574trlr (by decide +kernel) c574trll_closed c574trlr_closed
theorem c574trrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrl.values = true := by
  decide +kernel
theorem c574trrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrr.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c574trrl c574trrr (by decide +kernel) c574trrl_closed c574trrr_closed
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 20993837287
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c0300cc0f300f000000c00f003f00
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d30340310330cccf330331
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccbf3233c8c323c37f0d00cbc32
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffc3f0cff03fcc0f0c300fcc3f
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 21249837287
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x52222815e2600012256f58054c6c2af02a6d961ebc0a9b65800000008a040558054c442af02a46d30055800010000000000402693800010000002a44401ebc0a91b4c
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabc00029d37af0000a74d78980548a77ade2a6d6c800000548975e2c015371c002800058a000a2a456296f5d36c7e1000a000a8b4055d36c7e1c4d20000e08ab78a9b5b2
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381347232285) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa9b00a82a440010000), (unpackWindows 10 3 5 0x1ebc15785e26f5bcab7adeb015789a40028000), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381347232285) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 21313837287
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0f0373c0d0c034003100cc7300d3c03000c03c300fc0000000f0003cc00fc0c
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffcc3f000ffcc33f0ccfc03fcc3cb33320c3c83c320c0cb3032cf0cbc033
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
