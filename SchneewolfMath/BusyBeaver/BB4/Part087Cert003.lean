import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c452M : Machine 4 := unpackMachine4 741112477
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c0fb0fd00c83f3c307ccc030400c00c0c3033300fd
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 744312477
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307ccc30040c1003300c00c303030c0ccc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc032f3040fdc3f703e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 757112477
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3fb3fe00c80fd0ff703e3f3000c3330cf000c0c303fc00c1
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 760312477
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3300c1c30700c00c0c300030ccc
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03e03f70fd00c83f3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 763512477
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300c1c307c0c00c0c300030ccc
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcf200cb03233cb03e
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 766712477
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300c1c307c0c00c0c300030ccc
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300cb032c0fbcf3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 5889912477
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc304cc103f700c3004c3000c303000300c1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff300c80330fcc00f
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18689912477
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7cc1c304cc103f700cf004c3000c303000300c1
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcff3ffcc3f300cbc33cfcfc3f
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 837112477
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33803233383f303f40c1c30400c00c0c30c0330fd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 840312477
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3000300c1
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 843512477
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33b00e33383f3c3f70c103f400c00c0c300304032
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 853112477
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03070c1303030c00c0c30003330c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3383f3cfcf0f200cb03203c8cce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 869112477
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfec0c8cfe0fcf0fdc3040fdf03003030c000c0304032
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 885112477
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f303f000c0c3003c000c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff80fe03f403200f8cfe
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 891512477
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb03233cb0fdc3040fd00cbfccf330fccf03003030c000c33300c1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3f3fb0fe33fbff2cfc8ff2c0f83fe
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 2177912477
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcc0320fccff303f40c1c30400c00c0c30c0330fd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 3457912477
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3000300c1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 8577912477
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03070c1303030c00c0c30003330c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfcfccff3333f0f200cb03203c83f3
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14977912477
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3c0c83f33fcf0fdc3040fdf03003030c000c0304032
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 16257912477
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f40320fcc0c100c0c300033c3d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1029112477
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f300380fd00c80ce03040cc0f303f000c0c3000303c1
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1032312477
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30001030400c00c0c300fc00cc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc00e03f43fd00c80ce
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1035512477
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f300380fd00c80ce03040cc0f303f000c0c3000303c1
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1045112477
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300c0fc33f03fc33303cc0c3000c30300cc0cf0
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf30fcc03070cc3330f0c0c3330c03303cc
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8332ccc83fdcff40fdcf04fc1c3f4032
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff30f3b3ce0fcf30e033b00ecfc800e0c3b0ce
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1048312477
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c0c3003c000c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3803203043c103f400e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1051512477
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100300cc0f303f000c0c3033c0ff0
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3833203f43fd00c800e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1054712477
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04fcc03043ccc330ccccf330c1
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ecc3800e0fcb3f2c03b33203cb032cff40320ccb0f2
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3ccccf330fcf03330cf3cec3383ce00cc333
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1061112477
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073cc33303cc3f300cc0030c0ccfc003030c03f03fc30cc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803e00cb0320ff4fc103f70fdcff703e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1077112477
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe00c83c103f403e0f3000c03300f000c0c300fc00c1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1080312477
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f300f80fd00c80fe03040cc0f303f000c0c3000303c1
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1083512477
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3033cc0c330f0ccfc330000c3c0333030000c0303003fc3f00c
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32f00c80fc1003f7c0fd3ff33ffccfcf300fcc0ff3000c1
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fbc03e0ffc8fff2fffc8f3f2fcfc803f23c3cbf0f20cfc80ff2
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcccffef3ff803f330ffbc3fe303fbc0fe00ff80ffe
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1086712477
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f300f80fd00c80fe03040cc0f303f000c0c3000303c1
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1093112477
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fcc00e03f403203383cc030400c00c0c3003303c1
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1096312477
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103040cc00c0c3000303cc
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc00e03f43fd00c80ce
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1099512477
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fcc00e03f403203383cc030400c00c0c3003303c1
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1109112477
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030c3fc000cc0333303cc0c3000c30300cc0cf0
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04fcc03070c133303cc3c300ccc3333cc
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f20ccb33203cb3fd00cb0fd3f040fd0ff7032
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3cecf383f3cc380ce003b00e0c3b0ce
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1112312477
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c0c3003c000c
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3803203043c103f400e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1115512477
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f30ff000c0c3033c000c
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3833203f43fd00c800e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1118712477
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fdcf04fc103f70c13304fcc0f333cc03043c1
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30ecfc800ec0380f2c3c833200cb032ccc83f2
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3ccccf330fcf03330cf3cec3383ce00cc333
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1125112477
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c133300ccc33000c00c0c3030303cc
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200fb3fdc3f43fd00c80fe
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1141112477
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe00c83c103f403e0f3000c03300f000c0c300fc00c1
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1144312477
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc03e03f403203f83cc030400c00c0c3003303c1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1150712477
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f803200f83fe0f043cc030400c00c0c3003300fd
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1157112477
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc80fdc3f40c13f33fccc3043cc3333ccc033003030c000cc3333cc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3b3ce3f383f3c33b00e033bff2cfc8ff200383ce
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1160312477
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc83fdcff40fdc30403dc3f40013f33fcc333003030c000cf3300c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3cffce03cc3f3cf3b0ce0f3bff2cfc8ff2c038fce
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1163512477
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f2c3f70c103f4032ff33ccc3f3000c00c0c3033300c1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcf0ce0f3b00effc800e033b3ce
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1173112477
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce00fcc0ff2033f400323033833cc003043330000c030300003000fd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1176312477
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf33000c30333c0cc303c3c0f0000c300300c0c0000c
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30307f3010030700c10cc073301fcf30c001f0004f301
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2f3fc8003203fcb0ff2fcf0400fd0cf0733c13cf0700fd
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3c0038c0cecffc8fff2fffcbc0ce
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1182712477
noncomputable def c500tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c500tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ccffc0000ccc03333f00f3c33cf00cfc03ff0
noncomputable def c500tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c500tlll c500tllr
noncomputable def c500tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcccf33033ccccf333f0c0cc33330c0fc3330cc
noncomputable def c500tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40cfd0030400fd303f4ccfd
noncomputable def c500tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c500tlrl c500tlrr
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c500tll c500tlr
noncomputable def c500trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c8cf32303c80cf200cc8c332300c80c32330c80f32
noncomputable def c500trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce33c3800ce30338cc0e03fc8cff230038c30e
noncomputable def c500trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c500trll c500trlr
noncomputable def c500trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330f0cf3c3300ccc303330f380fce33f3b3033
noncomputable def c500trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3ccfcc0ff30ffcc03f303ccc3f33cfccc33f3
noncomputable def c500trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c500trrl c500trrr
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c500t⟩
theorem c500tlll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlll.values = true := by
  decide +kernel
theorem c500tllr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tllr.values = true := by
  decide +kernel
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c500tlll c500tllr (by decide +kernel) c500tlll_closed c500tllr_closed
theorem c500tlrl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlrl.values = true := by
  decide +kernel
theorem c500tlrr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlrr.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c500tlrl c500tlrr (by decide +kernel) c500tlrl_closed c500tlrr_closed
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trll.values = true := by
  decide +kernel
theorem c500trlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trlr.values = true := by
  decide +kernel
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c500trll c500trlr (by decide +kernel) c500trll_closed c500trlr_closed
theorem c500trrl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trrl.values = true := by
  decide +kernel
theorem c500trrr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trrr.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c500trrl c500trrr (by decide +kernel) c500trrl_closed c500trrr_closed
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1189112477
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03203f40c1c3070fd3f30cccf33000c00c0c303033fcc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfcf0fe0ffbff2cfc8ff2c0fb3fe
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1205112477
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff83f20ff4032c0f80c13330fcc3fc003030c0cf000300fd
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1208312477
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccf033033ccccf33000c000c0303000030c0cc
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf07c0c10030700c13030433c1
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcbcff20ffcb0ff2c03f4003203fc8cff2
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcf03f330fcfc0fefffcb003e303f803f3
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 1211512477
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf200cb03203f40c1c3070fd3f30cccf33000c00c0c30f033fcc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ffb03ec3f8ff20fcb3f2ffcb3fe
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 1214712477
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff803203040fd333003030c000c3f303f2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 453568477
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 456768477
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe300c3c100f4032033000100c00f000300c1
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 459968477
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 463168477
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300f40320038001030400c00c00f003303c1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 469568477
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 472768477
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe300c3c100f4032033000100c00f000300c1
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 475968477
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 479168477
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300f40320038001030400c00c00f003303c1
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 485568477
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc33f03fc30f000c0c3003c0cf0
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304fcc03043cc03330cc33333cc
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcf04fc100f40fd
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0c803ec0fb0fe
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 488768477
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3073cc30070ccc0300cc0f30ff00fc33f0c3c0030c0c00f033c000c
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0fe0ff8032cff4ffd00f8cfdc0f4c3d3f04cc10f073c100f43fd
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 491968477
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3230f403200f80c10f0400c00c00f0033003d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 495168477
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 501568477
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 504768477
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 511168477
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1730384477
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f30700c00c303000300c1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf200c80f2c3cbcf2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 3010384477
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f33c80f2c3cbcf2c0f70c100f700100c000c0304032
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 4290384477
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f33c80f2c3cbcf200c803dc0f40c100c000cc307032
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 5570384477
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c030c0100c30300033c01
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f003300cc0fc3c8cf2c0f403203cbcf2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 15810384477
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330700c00c30300033c01
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3c8c0330ff0f2c0f403203c8cf2
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 453592477
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 456792477
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0403d00380010c0400c00c00f003300c1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 459992477
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 463192477
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c3003803d00c800303040010c0400c00c00f003303c1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 469592477
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 472792477
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0403d00380010c0400c00c00f003300c1
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 475992477
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 479192477
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c3003803d00c800303040010c0400c00c00f003303c1
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 485592477
noncomputable def c534tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d5656ec1ca8d595bb0001d3656ec1ca8cd95bb08aa33656ec00070113bb072a2044eec1ca88000ba000000000600002000050c8aa20002e822a88113bb0
noncomputable def c534tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa20001570007011355c72a35bd6ec22a8d6f5bb072a20001571ca8cef5bb08aa33bd6ec22a882f5bb0001c0bd6ec1ca882f5bb0001d3bd6ec000756f5bb0
noncomputable def c534tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381783325616) c534tlll c534tllr
noncomputable def c534tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d3bd5571ca8cef555c001c0bd5571ca882f555c8aa20bd5570007559555c72a35655571ca8cd9555c8aa2044d5700074d9555c8aa336555722a8d59555c
noncomputable def c534tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaddce40005eb77390000cab1ce40005eac739000089ddce4000226c711011400226762a8d6f555c001d5bd5571ca8d6f555c0000000c805515000899d
noncomputable def c534tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381776377180) c534tlrl c534tlrr
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969377850716) c534tll c534tlr
noncomputable def c534trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5454cadeb140e55eb7ac5039489deb155152277ac50394cadeb155155eacac50394005eb1551532acac5545489b2b140e532acac503957ab2b155150017ac5
noncomputable def c534trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x394005e35951500178d65454cab23580e55eac8d654557ab23580e5226c8d6545489b23580e500088ce01140000e095150000382545400223380e532ac8d6
noncomputable def c534trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448845474501) c534trll c534trlr
noncomputable def c534trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d36558adca8cd9562b0008044d8adca8811362b8aa2044d8ad5155eb78d6228e000100d51532b78d6545489de3580e532b78d603957ade35a2a38000403
noncomputable def c534trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72a35bd58ae2a8d6f562b72a33bd58ae2a8cef562b001d5bd58adca882f562b8aa20bd58ae2a8d59562b001d56558adca8d59562b001c0bd58ac0074ef562b
noncomputable def c534trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381774935595) c534trrl c534trrr
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61507860694) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61507816133) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x17add95ba277002f5bd677a82f5ab2b3654089deac655889b00040000), (unpackWindows 8 3 5 0x8aa2e5440072a2a039402280020000), c534t⟩
theorem c534tlll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlll.values = true := by
  decide +kernel
theorem c534tllr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tllr.values = true := by
  decide +kernel
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381783325616) c534tlll c534tllr (by decide +kernel) c534tlll_closed c534tllr_closed
theorem c534tlrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrl.values = true := by
  decide +kernel
theorem c534tlrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrr.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381776377180) c534tlrl c534tlrr (by decide +kernel) c534tlrl_closed c534tlrr_closed
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969377850716) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trll.values = true := by
  decide +kernel
theorem c534trlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trlr.values = true := by
  decide +kernel
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448845474501) c534trll c534trlr (by decide +kernel) c534trll_closed c534trlr_closed
theorem c534trrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrl.values = true := by
  decide +kernel
theorem c534trrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrr.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381774935595) c534trrl c534trrr (by decide +kernel) c534trrl_closed c534trrr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61507860694) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61507816133) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 488792477
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x304c3010cc040301303303001c0c0400cc00030c00cc03c00030300c000f0303c300cc
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c30030f00c3c00fb0032000f83003c00f433c1000f703c10c30403c130f040032
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 495192477
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 501592477
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 504792477
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 511192477
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 549496477
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 549568477
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03f803ec0fb0fe00c83fdcff40fdcf04fc1c3f7032
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 549576477
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fd00c803e03300c100c0c3000303c1
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 565440477
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f0403200f80cc00c00f000300c1
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 3131840477
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f00f8cf2f3cb03e03cb0c100cb00100c000c03070f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15931840477
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330700c00c30300033c01
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0f8c0330ffcf203cb0f233c803e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 14658288477
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f0c00c003f000c800cd0c33400f200304000c00c30f030000c0303000cc00cc1
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 14658384477
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f7c0c00c0c3000300c1
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fc8c03
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 21064640477
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc3c100c800e033000100c00f000300c1
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 21096640477
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00400c10033300cc30330c0f00003000f0000c0c030c03c0c00c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003f000fb003e0c00c33c1000cb03c10c30403c130f070032
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 21099840477
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0330c803ef00c0c10f0400c00c00f00330032
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 757464477
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100300cc0f30cf000c3c3003c03f0
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fe0ff803e33343cd00cb03e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1986288477
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03c8c3333370c13304032cc3300c0c33c3000c303000300c1
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 3266288477
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c032c304ccd03cb30cc00400c00c3c300c300c1
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4546288477
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303f032333403203cb30c030400c00c3c300c330c1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 5826288477
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c00c303330cccc0000c00cc30330000c330303c0c0c330
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334ccc10f3073cc1c03040cc130c33330c003070cc1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c800f2c03c8c0f2333340032cc3340ccdc3334c032
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330fcc0ccc0f3333c8c0330c0ccccf3
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 8386288477
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c330c300c100c3c300030ccd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 9666288477
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303cccd00c80f20c300c100c3c30003000d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 12226288477
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c30330003c00f20c3340032000cc0cc100c3000c100cc000300c0c0f0300003000cd
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 14786288477
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c8c330c300c100c3c300030ccd
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 16066288477
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00730c3c33f0c003300c00c3030f0c030c
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2c3c8c333337ccdc304cc1f304032
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 17346288477
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c33f0c030430c00c3c30003330c
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f2f334032f0cb0f2
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 18626288477
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f0cfc3030c00c3c30003330c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f23337ccd00cb0f2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 22466288477
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc00320033430cd003c8030c003040330000c0f030000300cc1
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1986296477
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc01003040c0100c33030cc3007033000030f030000c0c03000cc0c00c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f000cb0032003c8030dc0c370cc10c3040cc13330430cd
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 3266296477
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c0133004c00100c33030c03007033000030f030000c3003000cc3000c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f0c3340032003c8ccc100c340cc1c0304c0c1c3307030d
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4546296477
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03073c0100304cc01030070c010f007030c00030030cc0cc000303c0c0033030cc0c30c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c3033cc0cc00f2000c8c032c03c830cdc0c34c30dcf3070cc1333043cc100c3730cd
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 8386296477
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc300f000c8030d0c33400f200304030c030040330000c0f030000300cc1
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 9666296477
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c00f20c0cc30cd00034030d000c800c1000040c010003000303c0c0033000c300cc1
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 14786296477
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc303f000c8030d0c33400f200304030c030040330000c0f030000300cc1
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 16066296477
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c01f3004f00100c33030c03007033000030f030000c3c03000cc3c00c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0ff00320c3340032003cbccc100c340cc1c0304f0c1c3307030d
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 18626296477
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11c01ea782b77007a9e024203d715321080f5c54cbc203d7153155b800050c012001e9532ad4800018000000000601474800018000080001432b78007a54c
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x155b8f587290121ae61ca6ea38003d25555a000f4940020f58729011401eb076b75007ac1d841c3d72782f070f5c9e00000000c8048a38003d25
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620370446816) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xade1ae4e0e49050f5cc552421ae4e0e61086b93839bc21ae4e0e40020f53839556e3d4e0e6b786b987298421ae61ca6f086b9872982aa01eb8d40486b93839
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20aa800068f82aa000efac8a38000483ba8e000120d55680004832414000ebaaf050003aeabc143d731540450000382add40000e0a105007aaf2
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269101018197) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620735596329) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1eb801e80018000), (unpackWindows 17 3 5 0x2ab782ab5bc2f08421024200241556d6eabc150828905008aba8e451c0020000), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620370446816) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269101018197) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620735596329) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 709504477
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38c33333403200380cc03040f000c3c3000303c1
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 712704477
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320c380c100c3c300030ccd
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 719104477
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303cc30e00cb032cc380c1c30400c00c3c303030ccd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 725504477
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5562db49aa15588ed26a8001cdb49aa1558800050c000000006014748000180000800014300020ed26a8
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16935ce48a38003b258a8e000ec94000000320155623b494d000736d25345562db494d00005a4d711
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894589748) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39526dab280e50076acaac5401dab28045007691e8aab6936d140450000382ac540000e0ab15007691e
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aab693636e2aa80038db72ab693636e2a38000483039526da55ab1549b6956228e000120dcaa80038db
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960651938506) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970008283973) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d803b36d21da569340018000), (unpackWindows 11 3 5 0x11555caaaab1001d58a80e5008a8a8e451c0020000), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894589748) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960651938506) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970008283973) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 731904477
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334000c00304f3f0000c0f0303c3c0fff0
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc30330cccc030e0ff340032030c80f0e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 741504477
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff00030c0c33c3cf000c0c30f0c0ff0
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccd03070c1f330fccff300cd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8f32fccb03ec0c83323f37fcd00cb332
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 744704477
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8c3333340320cf80c1c30400c00c3c30c030cc1
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 751104477
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0c00c3c3000300c1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3ec0c833eccfbf3e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 757504477
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf83033000c803c10c334003e03330000c0033000f0000c0f030033c000c1
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 3266312477
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03230cc0c100c3c300030ccd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 4546312477
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc33c0c80f2303f0c1333400c00c3c300304032
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 5826312477
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3300cb03203cc0c1c30400c00c3c303030ccd
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087
