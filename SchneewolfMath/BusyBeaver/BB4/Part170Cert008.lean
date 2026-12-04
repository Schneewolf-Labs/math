import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c446M : Machine 4 := unpackMachine4 399381397
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334000d030340f31030c40331003c40fcc0333003cc0f0c000300c0c00c30003300031
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0330c0c0f033300c3c0e3000c03030ffc83cf20cfc83f320f0c833320c3c8300e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 11919701217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f30380ce000c00d033403100c0c3003c4c32
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 24719701217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d003c40cf1000343330000c0303000cc00031
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3000c00c33030c330e0333430320c03800ce
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 8079861217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc8cf2033400d0c34c3203c40310cc433000c0c303cc03f1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfc30f003cc0ccce3038f0e3f3b3c3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 10639861217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf20cc8f32033400d0c34c3203c40310cc433000c0c303cc03f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f3c3c03c0cf030f003cc0ccce3038f0e3f3b0c3
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 11919861217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc83c320ccc800cd000340c0d0c0c80f31030c403310f0c000300c0c00c30000c400f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0333c03cf33c0cc30303c0c00cf3300c3c0e3000c3ff20f3c833f20c0380303
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 20879861217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f10fc400d0fc0ff000c0c3033c0031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcfce30c8c0e333b003
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 23439861217
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23cc8cf2033400d0c34c3203c40310cc433000c0c303cc03f1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff3c3c0fc0ffc30f003cc0ccce3038f0e3f383c3
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 4238277217
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003c00c0cd00c0c3003c4002
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 4239877217
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80320cc80f23cc00f100c0c300cc00cd
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0f0f3c3003c0c33c3b003cc0f0c3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 10637797217
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00c0cd00c0c3003c4002
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 10638277217
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003c00c0cd00c0c3003c4002
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 10639877217
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fc30c00fcc0cf0ec00c0c300c80f1033433000c0c303cc0c0e
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 11916837217
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003c00c0cd00c0c3003c4c0e
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 23437797217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fcc0cf0ec00f0c303080f1033433000c0c303cc0c0e
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23438277217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fcc0f0030c0f0c330380cd0308f3000c0c3003c4f0e
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 23439877217
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff3c300ff0c3c00f3030f0cc0e03340f23cc003030c033003c4f0e
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 24716837217
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030f003cc0f0c330380f1033433000c0c303cc0f0e
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 396853217
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b0033cc00f100c0c300cc00cd
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 397021237
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc403310ccc73331cc0c0c00c000c300300c0c3c00c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e3000cf0c2fc308300e30337c0cd303c7c0f10033430c2
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 397021277
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331fccc4333130cc7c331cccc7c00c00cc73030000c03030300330331
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038c003cc308f0c2fc30bc0cdc000b00cdc03c400cd3033430c2
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 397021337
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cc2303833100c0c30c0300f1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 397021397
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033308c0e000c33103c400c00c0c30c0300cd
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 397021437
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33100cc433313ccc4c03c000c03030cc0c3c03c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000ff0c20c03830c200334c0cdf0334f0c2
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 397021497
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c30c20c038c00300cc400f1000c03030300f000cd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 397021537
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033f08c0e0f340f10334cc2cff303cc3f0cf000c0c303fc0331
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 397021577
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cc2303833100c0c30c0f00f1
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 397021597
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf333c0cc4f3000c0c300cc303c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0033308c0e3c3b303
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 397181217
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4f3000c0c30f0c3f30
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d003700d30340f1ccc4f31fcc70f1
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080cdcc34f0dfc370cd
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0efc08cc2f308f0e
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 397341217
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc733130c4031c0c7c313cc0330ccc0c3000c3030f0c3f30
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340cdcc37c0d0c34f0dc037cf100370f1fcc40f133c4c0d
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330bcc20308f02fc0b0c20c08c02f0080023337ccdc00b302
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30c303000f003cc0f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1677501217
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40f000c70310cc0f3000c0c30f0c3f30
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f1003700d03c70f1ccc4f31fcc43f1
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c08ccdf334c02fc340cd0c3730d3c370cd
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00f3c38cce330bcc2303b003
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 14477501217
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd3ccc7f331003c40331000c03030cc0c03331
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fff0c2f033430c23c308300e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 397821257
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cc2303833100c0c300c300f1
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 397821277
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330380c23308f0e03c430c0cc433000c0c303cc00cd
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 397821297
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38cc2303b00303c430c0cc433000c0c303cc00cd
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 397821337
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e3308c0ec00c33103c4f3000c0c300c300cd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 397821377
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38cc2303b003033433103c4f3000c0c300c30002
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 397821397
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3000cc0e3c3b003033433103c4f3000c0c300c30cc2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 397821457
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033c3cc3f3000c0c30f0c003c
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340f133c7cf10cc4f3100c4c31f0c7f31
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bccd300bc02fc340cdf03430d3c34ccd
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc3b003cc0fc0e330bcc23038f0e
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 397821557
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e3308c0ec00c33103c4f3000c0c300cf00cd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 397821577
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330380c23308f0e03c433c0cc433000c0c303cc00cd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 397821597
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38cc2303b00303c433c0cc433000c0c303cc00cd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 398141217
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38c0e0c3b003033433103c433000c0c303cc0cc2
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1678301217
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33130c7c3100c40f0c3c30313cc0330ccc0c3000c3030f0c3f30
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0034ff1ffc700d0fc4cf1f3c40f13cc7f31c3c73f1
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef308c0efc0bc023c08cc2f3370cd3337f0dcc34f0d0334c02
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ff03f30f003f303c30fccefc38ccec00f00f
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4238301217
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fcc0f0c3c00cc0e3c3830303080f10334f3000c0c300cc4cc2
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 8078301217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c30c3f0033038f0ecc0c0f10334f3000c0c300cc4cc2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 10638301217
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fcc0f0c3000cc0e3c3b00300080f10334f3000c0c300cc4cc2
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 11918301217
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c30fc00cf0e000f30333080f10334f3000c0c300cc4c0e
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 20878301217
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f080cd03c43f10f34cf03fc0f3000c0c3003c0331
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff303c30cfce3c38ccec00f3c3
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 23438301217
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcc0f0c3c00cc0e3c3830303080f10334f3000c0c300cc4cc2
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 24718301217
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030f0c3c00cc0e3c3b303033433103c433000c0c303cc0cc2
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 398621237
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3a3471500006bb8a040005dd47150000ea38a04059800645c0000000ca04000468e2810166e8c63400599aee8d0016777463400028006ba800000000600b340000c982cda001aea0059c6318d0
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26d500003032cda00015980550000303000b18d26e8002ddd49ba000ae8d26e800280d79ba000b18c6934002ddd1a4d000ae8c693405980d77350000035dc5405980196a1000a6bba934002800050e
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x6bc63474697752318ba31bba26bb80030000), (unpackWindows 4 3 5 0x16659b40028000), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 398621257
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ac2739d8016a01ce76005ada139d8016a39ce762afa80039d8000000006015b38000180000a00232c005aced09d8
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1198150001685a0540004276815000139da0540004ed0281016a0021590000000328100010b40a040002330281
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ce73b55000b684ed540028e73b55000b09ced54002ced0b552d54000368405a8ed07a9016a39da0f4b578073b55
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560000403000b09dab08002ce76ac2000a0466b08002da16ac2aab60000e08002800060e2d5e01dab080028e76ac2
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778731743341) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932791589661) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x46673b42761ced685803b4e7384e639ced0980739da000200018000), (unpackWindows 6 3 5 0x2aad80b52d5e5aa80028000), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778731743341) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932791589661) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 398621277
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000ff0f20c03bc03200337c0cd0c3cbf33100cc4f3313c03000300c0c33030fc03000f1
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 398621297
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100c34f00c030c403313c3c0f3f0000c030303c0c0fff0
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c30f20c038c0030ff3433320033430cd0cf343f32
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 398621337
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0f10334cf23033c0c00c0c300030331
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 398621377
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cf2303833100c0c30f0300f1
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 398621457
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e768150001075a0540003a7681500013b40a0400000032810000eb40a040002330281016b39ce76005ac1d39d8016ae9ce7600028008cb0000000006017b38000180016b683a76005a80085e4
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560000403000b39dab080028119ac2000b075ab0aabd8000382000a0001838002ba76ac2000b39ced54002c1d3b55000ae9ced5405a8ed072daaf6000ec74b558000da1000b683ad54b55807686d
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153045) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1199cece9da0eb00769ce6e9ce0e98ed0b41c00200018000), (unpackWindows 5 3 5 0x557b016a5aac0028000), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153045) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 398621477
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14651c54000323471500011a38a0400000032810000ca38a040001aee281016718c6340059d1918d00166c8c63400028006ba80000000060269c800018001663a3234005980064dc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa035e6e80550000303000ac8d26e8b348000c9a000b46526e8002c6349ba2cd2000e994002b231a4d000b18c69340028e8ca4d0000035dc540598074625000b4646934002800050e
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1af18d191a519400e918c5918d1911d1800180018000), (unpackWindows 4 3 5 0x16659a40028000), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 398621497
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c30f20c038c00300cc400f1000c030303c0f000cd
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 398781217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d03c7cf1303433100c7c313cc003030c3c30fcc3f31
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cf0e303bc0efc38cf23ccbf3230c80cd3337ccdf0cbcf2
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 398941217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0df03400d303430d0cc7f3000c7c3000c0c303cc00f1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3fc3bc0e3c3b003f3cbf3233cbc32f334c323cc8c0e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 10639101217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8c0ec00c0f100c0c300cc40cd
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 11919101217
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000f003003c0cd33c833100c0c3003c4c0e
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23439101217
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fcc0e333b00303c40cd00c0c300cc4cf2
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 24719101217
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c380cd33c8ff23cc033100c0c300cc00f1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffcf0fc3fcc0f0c30f0ff3f
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 399421237
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0f10334cf203303cc00c0c300030331
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 399421337
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f303c30cf0e3fc8c0ec00c0cd0cc40f13cc003030c03300f30cf2
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 399421397
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f303c30f0033038f0e0c0ccf203c40cd0f3003030c0f300cc4ff2
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 399421597
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433103c4f3000c0c300cc03fc
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0f0033fc8c0e3c3b303
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 11919741217
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcc0f0c3c00cf0e0f3830333c80f10334f3000c0c300cc4c0e
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24719741217
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203c40cd33c8f3000c0c300cc0331
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f3c303ff3033c383cec00f0c3
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4239901217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e3fc800e33c833203c83f2033433103c433000c0c303cc0032
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c3c0cfcf0f0c30f0c00fcc0f0030c0c3ce3c380ce000c0c3
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 8079901217
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f0c3cf0f0033038f0ecc0ccf203c40cd3cc003030c03300cc4ff2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 10639901217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c40cd0cc8f3000c0c300cc0331
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c3cf0f3033038f0ec00c0c3
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 11919901217
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f0c3cf0c3033c3b003cc0cff20334cf20cc403030c0f3003c4c0e
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 20879901217
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc40cd0fc0ff000c0c3033c0331
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0ffcfce3fc8c0e333b003
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 23439901217
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c40cd33c8f3000c0c300cc0331
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c3cf0f3033038f0ec00f0c3
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 24719901217
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f10334f3000c0c300cc0331
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c3cf0f3033038f0ec00f0c3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1677029217
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c033000c0c30f0c3330
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff103343f1c3c4cf1f3c73f1
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e303bc0e0c38f02f334302cc0bf02
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f030f0c3c03f003fc38ccef33b303
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 2957029217
noncomputable def c526tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc33330c0cc0c330f0cc0f030fc0c03030000c0c030cc0c00330
noncomputable def c526tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1333c3ccf0c00c7c0f0033c300f0fccc000f0303c30cf0
noncomputable def c526tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c526tlll c526tllr
noncomputable def c526tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc4c3f13f3c7fcf100fc7ccf10f3c70cf1cc3c40cf1333c73cf1
noncomputable def c526tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c334c0cdf033430cdfcfc400cd0cfc733f13cfc700cd
noncomputable def c526tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c526tlrl c526tlrr
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c526tll c526tlr
noncomputable def c526trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c08c302ff334300200c083ccdcf334cccd033370ccdf3334fccd
noncomputable def c526trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30e0cc38030ec0c38c30efcc08300e0cc0b33023cc08f00e
noncomputable def c526trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c526trll c526trlr
noncomputable def c526trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc003cf338fcceff338f0cefc33830ce3cc3bf30ecc3383cce
noncomputable def c526trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ff0c3fccc33003fc00f0330f0cc3c030cc0c3f030cccc3
noncomputable def c526trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c526trrl c526trrr
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c526t⟩
theorem c526tlll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlll.values = true := by
  decide +kernel
theorem c526tllr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tllr.values = true := by
  decide +kernel
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c526tlll c526tllr (by decide +kernel) c526tlll_closed c526tllr_closed
theorem c526tlrl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlrl.values = true := by
  decide +kernel
theorem c526tlrr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlrr.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c526tlrl c526tlrr (by decide +kernel) c526tlrl_closed c526tlrr_closed
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trll.values = true := by
  decide +kernel
theorem c526trlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trlr.values = true := by
  decide +kernel
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c526trll c526trlr (by decide +kernel) c526trll_closed c526trlr_closed
theorem c526trrl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trrl.values = true := by
  decide +kernel
theorem c526trrr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trrr.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c526trrl c526trrr (by decide +kernel) c526trrl_closed c526trrr_closed
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 4237029217
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1303c3c0f0003c400f0000c03030cc0c300f0
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3cfc7f3f10033433f1c0fc4c3f1f0fc733f1
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf302f0c083302ccc0b0302f0337000200c08c302
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003cf0ce0c03830cecc33bf0ce
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 9357029217
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccc0f30fcc3c3000c303030c0330
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf130c7c3103c7cf1
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023337ccdf00bf02
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03f303333bccec00c0c3
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 14477029217
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc400cd00fc433f13cfc4c0f0f03c33030000c03030003c000f1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f3c33bf0ce3000ff3020c0383302f033403023cc0830ce
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 15757029217
noncomputable def c530tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0033030cc3c330cc0c0f030000c3c0300c0c3f030
noncomputable def c530tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4ccf0f33c33031303c3c0f03ccc3f330003c00cf0
noncomputable def c530tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c530tlll c530tllr
noncomputable def c530tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc7fcf100fc433f10f3c73cf13c3c7f0f1033c4fcf1
noncomputable def c530tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccdcc334f0cdfc337c0cdfcfc400cd3033430cd
noncomputable def c530tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c530tlrl c530tlrr
noncomputable def c530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c530tll c530tlr
noncomputable def c530trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0803020cc0b33023f337fccdf33343ccdcf334f002
noncomputable def c530trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ef0c38330eccc38030e0c038f00efc038c30e
noncomputable def c530trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c530trll c530trlr
noncomputable def c530trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030cc003f000c00c30f338fcce0c338f0cefc33bfcce
noncomputable def c530trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcccc3f030c0cc3c330fccc3
noncomputable def c530trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c530trrl c530trrr
noncomputable def c530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c530trl c530trr
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c530t⟩
theorem c530tlll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlll.values = true := by
  decide +kernel
theorem c530tllr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tllr.values = true := by
  decide +kernel
theorem c530tll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c530tlll c530tllr (by decide +kernel) c530tlll_closed c530tllr_closed
theorem c530tlrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrl.values = true := by
  decide +kernel
theorem c530tlrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrr.values = true := by
  decide +kernel
theorem c530tlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c530tlrl c530tlrr (by decide +kernel) c530tlrl_closed c530tlrr_closed
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c530tll c530tlr (by decide +kernel) c530tll_closed c530tlr_closed
theorem c530trll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trll.values = true := by
  decide +kernel
theorem c530trlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trlr.values = true := by
  decide +kernel
theorem c530trl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c530trll c530trlr (by decide +kernel) c530trll_closed c530trlr_closed
theorem c530trrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrl.values = true := by
  decide +kernel
theorem c530trrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrr.values = true := by
  decide +kernel
theorem c530trr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c530trrl c530trrr (by decide +kernel) c530trrl_closed c530trrr_closed
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c530trl c530trr (by decide +kernel) c530trl_closed c530trr_closed
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 397189217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30030c08c0e03c403030c00cd
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 397349217
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e3038003033430200c0c3003c40c2
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 397509217
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033038f0ecc0c0f1033433000c0c303cc0302
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 397829217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b00303c40cd00c0c303cc0302
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 397989217
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0e0c08f023c3800200340cd00c403030c0f3003c4c02
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 398149217
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33038f0ec00c0cd0008f3000c0c3003c4302
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 398309217
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33c38003c00c0cd0c08f3000c0c3003c4c0e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 398629217
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3cd0cc8c0e3fc00f100c0c3033c00cd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 398789217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c40cd0cc0f3000c0c30f0c3f30
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c30c38f0e0cc8c0ef03bf0e
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 398949217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10334ccd0cc0f3000c0c30f0c3f30
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c30c38f0e33c8c0ef03bf0e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 399109257
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc8c0ec00c0f100c0c300c300cd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 399109297
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3c00cc0e3c3b303033430c03c433000c0c303cc0332
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 399109337
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0033038f0ecc0c0f10334f3000c0c300c30332
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 399109357
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c800d00c40f10334c0c0c30f3000c0c300030f0c
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c0ff03c30cc03f00cf0e3cc8c0ec00f303
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 399109377
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f1033400c00c0c303cc030c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03c30cc033038f0ec00f303
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 399109397
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cf0e000f3030cc80f10334f3000c0c300c30c0e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 399109437
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cc0e0f34332c00c33c03c4cf000c0c303fc00cd
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 399109457
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333433c03c4cf10cc0f3000c0c30f0c3f30
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330f003cc0c0c30c38f0e0cc8c0ef03bf0e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 399109497
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc8c0ec00c0f100c0c300cf00cd
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 399109557
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0033038f0ecc0c0f10334f3000c0c300cf0332
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 399109597
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3c00cc0e3c3b303033433c03c433000c0c303cc0332
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 2959429217
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcbcd85400000032810000c38ca040000113615541e00526a0002cd979a8000000006000004d87180000a00226a1507cd979a8
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea832f363d2aa00a4d8f5ea8029363d2aa0cbcd8f4aa832f37b17aa0044dec4aa802937b17aa00a4dec5ea832f37b1
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732293052337) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1507801454e015579b2f0a0f55e6cbc2541e0021538055526cbc2000179b0e08002800050e000b361d43a0f5526cbc2
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20f55e6c85f83d4000294e0f5226c85f83d549b217c0555e6c81f0154000100c055226c81f015549b207e0f50000a23
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445203637582) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36094850) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1365c00a32f30526044ef36526c44d800226c38000), (unpackWindows 7 3 5 0xf540aa82a0f83d402a80028000), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732293052337) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445203637582) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36094850) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 5519429217
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320c3340ccd0f33403f10c3c40cf10f3c400cd
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030f33b00033000cf30e3c038030e0cc3830ce
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f3330fccc33003c0cc3c030cc0c3f030f0cc3
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 8079429217
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f0033c38ccecc0c3320fc40cd03c003030c0f3003c4c0e
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 15759429217
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000c38ca0405ceafaba80001abcaee00556af2bf05562006aea0002eafaba8000000006000005d87180000a0022ea1558eafaba8
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ec3820001abb0e08aaa83576452aab7d5d914002df576652aaa045e2c4aaa83578b10000045d8540005f57615000b795f2a4aaadf578b1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98923137) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5522eca9f0155abb2a7d558801a55e5563abe9578055000040355620021578002eaf255e000b761d4380006aec7160155abb395805ceaf255e
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b150357d6bac557d5f5ac0555f57d4b2e557d5f52eb150000d6b2ab97d5e4cc0550357d4b001c0d5e4ccaae0357933001d7d5e4ccb950357d4b
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960574647587) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1abe800d5f5706ae045f5796aec45d80022ec38000), (unpackWindows 6 3 5 0x5c9555556202a80028000), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98923137) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960574647587) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 20879429217
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc80f10fc40cd03c0cf000c0c303cc0ff0
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c38cce3f3b0c3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 22159429217
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337cf103c4cf10fc4f30fcc3c3000c0c300cc00f0
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc0c3c00f303c30cf0efc3bc0e0cc8c0e0c38cce
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 399589217
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b00303c40cd00c0c303cc0332
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 399749217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3c3c00cc0e3c3b30303c80cd0cc8f3000c0c3003c43f2
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 399909217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033038f0ecc0c0f1033433000c0c303cc0332
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 396877217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cf0ec00c30303c40cd00c0c303cc0c0e
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 399453277
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c4cccf3330f13030cf0f3c0c3000c3030f0c3c0c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cc0ec0cb00ef03b3fd3ff7cfdc3f4cfd0ff7ffd
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 399933277
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f203c40fdc0c8c0c0c3033000c0c303cc0f0c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c33c3b0030fcb3f2303b303
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 2956893537
noncomputable def c564tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3c3f00cfc333f000fc303f0000c03030cc0c0c3f0
noncomputable def c564tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ccffc0fff0fffc3cff003fc30ff033fc03ff0
noncomputable def c564tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c564tlll c564tllr
noncomputable def c564tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc00ff303fc0cff3c0fc003f300fc303f030fc
noncomputable def c564tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffc0fff33ffc3fff0cffcfcff00ffcc3ff3cffc
noncomputable def c564tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c564tlrl c564tlrr
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c564tll c564tlr
noncomputable def c564trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff10ffc73ff13ffc4cff1c03c40ff1c3fc7cff1
noncomputable def c564trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffd03ff70ffd33ff7c0fd003f700fd303f703fd
noncomputable def c564trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c564trll c564trlr
noncomputable def c564trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fceccf38f3cefcf38300ecfff4fffdffff433ce
noncomputable def c564trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3cc0cf3ff3bffce3000fc0cf
noncomputable def c564trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c564trrl c564trrr
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c564t⟩
theorem c564tlll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlll.values = true := by
  decide +kernel
theorem c564tllr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tllr.values = true := by
  decide +kernel
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c564tlll c564tllr (by decide +kernel) c564tlll_closed c564tllr_closed
theorem c564tlrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrl.values = true := by
  decide +kernel
theorem c564tlrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrr.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c564tlrl c564tlrr (by decide +kernel) c564tlrl_closed c564tlrr_closed
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trll.values = true := by
  decide +kernel
theorem c564trlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trlr.values = true := by
  decide +kernel
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c564trll c564trlr (by decide +kernel) c564trll_closed c564trlr_closed
theorem c564trrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrl.values = true := by
  decide +kernel
theorem c564trrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrr.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c564trrl c564trrr (by decide +kernel) c564trrl_closed c564trrr_closed
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
