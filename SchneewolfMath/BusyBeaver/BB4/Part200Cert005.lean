import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c445M : Machine 4 := unpackMachine4 182343557
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c43f130f7ffc00c03fc3ff3c31
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 182343577
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f10fc4c3d3ff3ffc00c03f00ff3c31
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffefff43f2f3f43fd3ff4cfe
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 185543217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfefff43fd3ff43f233f7c3d03f40f100c3c3130f7cfd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 188743217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4c3d00c3c3103c7c3d
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfefff43f233f83fe
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 134351337
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc0f3330ccfc300c03333303cc0c3000c30300cc30f0
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383c33c38cce0f383fd0fc8ff103c4cf103f4c0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 134351357
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc31cf30031c33330c03303ccc0333f0003333000c3030c3c030c
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30f38fce0338c0e3c38cce03c80fd0ff4cf13cc40f13fc43f2
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 134351437
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc300f0303ccc0f33030000c0c030f00c0f030
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3c3c4c0fd0c3f430f1303f000f1c03c730f1
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecc038f00e0c33b03f2c0ff4c3fd00fc8c3f2
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33cec0f38c3ce0cf380fc3
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 134351457
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff403f2c03c403fdc0ff43031cc0c7003c000c0003c300f000f1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c0fc3c3f0ccfc33033830ce30fc800cec033b30ce
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 134351537
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccce0f38fce0ff43f233c43f103f4c0e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 134351557
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10ff33fc03c40fc00c3030c0f30fc
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333383ce3f383f23fc40fd0ff4c0e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 7817551217
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c4f3000c0330ccc3031
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83fdcff40fdcfc703dccf70fd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0e3338ff233c83f2cfc8c0e
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc33f383c3cf0c0cf
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 20617551217
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c83fdcff40fd3fc703dc3f43f103c70f13fc00300fc33f0c0c73f1
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3f0c3c3cf0c0ffcf38cce0f38ff20fcb3f23038fce
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 7820751217
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fd00f703d0cf40f1c3c733000c03303cc0cf1
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb3323cc80f2c0c8c320ff73fd00c8332
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383ce3c380cec338c0e0c3800ecfc8ff2c03b30e
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfc3033f0cf330c3c33f380c3c30f3c3
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 20620751217
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43f1cfc4ff13fc00f100c03f0cfc30f1
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0c8c320fcb3fd03f70fd0ff4032
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce003b00e303b0ce
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c30ccc30f0cfc3
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 7823951217
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c433103c70f1ccc0f3000c0c300cc0031
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8c323cc80f2c3f43fd00f433d03f73fd
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3cecf38fce3038f0e0fcb3f23fc8cce
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3f0f00fc30c3c3cf0f30f
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 14223951217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fccf0c0fc33000f300e0c33833c3303c8c0fd00ff70031000c33030003c403f2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 20623951217
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c73f000c0cf00fc0ff0
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb3fd03cb0fdcfc4ff103f43fd
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c461tll c461tlr
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fcf0cfc303ff003cf38fce333b3f23fc8c0e0f383c3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 150351237
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c330383fd0fc8cce0fc430c03c43f000c00f000300fd
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 150351257
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c330380f20fc8cce03f40f10fc430c00c000c00c43fd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 150351337
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383c33038f0e33380fd0ff430c00c000c03c43f2
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 150351357
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c33c383f23038cce0ff40f103f430c00c000c00c40f2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 150351397
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfce000cf0e0fc8c0e33383fd03c40fd00c4030003030c0cc40f2
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 150351437
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c330383fd0fc8cce03c403c0cf0cf000c0c303fc00fd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 150351457
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff13cc40f133c433c00c033000f0c31
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333383ce3f38f0e0ff43f230380ce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 150351537
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c33c383f23038cce03f40f10fc403c00c00f00cf03fd
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 150351557
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383c33038f0e33380fd0ff433c00c003c03c43f2
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 150351577
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0f0cf0e0fc8c0e33380fd0ff433c00c003c03c40f2
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1439951217
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38c0e33383c30ff43f103f43f000c00f003c43f2
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 14239951217
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3f38c0e33383c30ff40f103f4cf000c0c303fc03f2
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 166351297
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f7c0fd0c3f730fd3c0330031000c0f030fc0c000f1
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc0033cf0ff3c33c0fbf03ef03c803f2cc0f830fe
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 166351337
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c40fdf330f0cfc33fcc3033ff00033f3000c3c30f3c3c0c
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c3f3fbf3e33f8ffef0f83f230f8ffdf3f43fdfff4f3e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 166351377
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c40fd33f7c0cf333cf000c3c30ffc3fcc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0ccfef3f8ffef0f8f3efff43f230fbf3e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 166351437
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfe3ff8c3e0ff43f2f0f8cfd03c40fdf3f0030f0c3c3cfff3cfd
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 166351457
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe03f0c03f20c3f8f0fefc0c400f1000c0f03cfc0f003fd
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 166351537
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3e33f8ffe0ff43f203f4cfdf3f4c3e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 166351557
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f8ffefffbc3efff43f230f8cfe
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 166351577
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f7cfc00c3c30f0f3ffc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefff8cfe0fc8c3ef0fbcfe
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 182351237
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30fc8c3e33f80f103f40cc00c000c0f303fd
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 182351277
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc40cc00c00f00fc03cc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe0fc803e30f8cfe
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 182351337
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cf3e0fc8c3e33f80f103f40cc00c03300f303fd
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 182351357
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c33cf83f230f8cfe0ff40f103f43cc00c00cc0cc40f2
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 182351397
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f0ccfe0fc8c3e3ff83f103f43cc00c00cc03c43fd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 182351437
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3e33f8ffe0ff43f203f4cfdf3f4c3e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 182351477
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 182351537
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0ff43f233f80f10fc40fc00c03f00ff00fd
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 182351557
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30fc8c3e33f83f103f43fc00c00fc03c43fd
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 182351577
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 182351597
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 185551217
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8cfe3ff83fd00c00f103f43f2
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 188751217
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c0fe33f83fe0ff43f200c00f103f4c3e
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1411159237
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c0fcf0cfc803fd00fc80fc3003c400cc00f30000c000c3003030030c0f1
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1411159377
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3dc0330c031003c4c00c000c0000cc003000cc
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc83032cc0c8003200cf4c33d00ff4c032
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c00c30c30c30030c3cb30f200fcb3003
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3c30cf00f3c00cf0f30f3cc303f0cc0cf
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1411159397
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf00f3c030300fc8300303f0c00f100ff400cc000c0c00c300c430f2
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1411159477
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803f2c0ff4c3fd0c0c800f1c03c7003c000c0003c300f003fd
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c00cfc033cc0cf33f0c3fc330fc80fc3c3f0f3fc3
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1411159537
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c03f203f0c00f1000c030f0300f003fd
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1411159577
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c03f203f0c30cf003c403fd000c0c03c003f030f2
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 3990359217
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f1ccc0f3000c0c300cc3031
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb032cccb0f2c3f43fdc0f733d03f73fd
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c3cecf38c03cc380cecfc8ff2c03b0ce
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3cc0f0f0f3c33f0cf0f
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 4022359217
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c73f000c0cf00fc0ff0
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb3fdc0cb0fd3fc703d03f43fd
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fecfc8ff2c0fb0fe
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0f0f3c33f0cccf
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 7811159237
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c3fd0fc8c0f0fc430c03c43f000c00f000300fd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 7811159257
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c0f20fc8c0f03f40f10fc430c00c000c00c43fd
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 7811159297
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d2e0000281e4b80000a04004533095c02245dd33c38b400002815f1c00425738be001095c00000000601ce7001095ce39c0042570004007095c
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65382971600176897c70005bede2f80016fb4004532dbed44b85dd1795ce70005bed44b800016340040065b9d0011ba65b278e70005bed
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8b800381744b802ee8bdceb8000817e3ae000205d7cb80008179716000100c0000ca740373a400177cb8e90005df25f2400177c800065bb403
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x971602ef94f8e700bb74b5f1c02edd2f8be00bb74b0224000f90c0896e99e4373a4000390f8e90000e435f24000390dce700bb74b
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37562718263) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87219618) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x177ba64bba532d00ca00140018000), (unpackWindows 12 3 5 0x44b9c5f17c971d273a404497c771ce739d2e2c0040000), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37562718263) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87219618) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 7811159337
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c0fd0ff430c00c000c03c43f2
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 7811159357
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3f20f0cf0f0ff40f103f430c00c000c00c40f2
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 7811159377
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1330c4c33133cc40f0c000c00f3000c30c031
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff40c3d00ff4cff1033c4ccf130fc4003d
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c30030f00c33f20c3c83cf200fc83ff2
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c3ccf0030c0fc30c33c03cf
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 7811159397
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c3c30fc8003303c3fd03c40fd00c4030003030c0cc40f2
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 7811159437
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c3fd0fc8c0f03c403c0cf0cf000c0c303fc00fd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 7811159477
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203f43fd30c833c00c033000f00f1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cc0f0fc8ff20f0cf0f
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 7811159497
noncomputable def c512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40cf133cf0c33c03cf0c031330f0c03c030f03f30000c00f30cfcc0033c
noncomputable def c512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f200fc8cffd30ff40ffd0c3c80cfd333f4cf3d33fc4c03d303f403fd
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c512tll c512tlr
noncomputable def c512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff0f300f03f0c33c3ccf0c3fc30f30c30c3cc30c3f03cffcb3003cfc0f3cc3
noncomputable def c512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c0fcf0cf3f33cf33f3f3ccf00f3f30cfcfc3c30cf0f33cc3cf
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c512t⟩
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tll.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tlr.values = true := by
  decide +kernel
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trl.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trr.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 7811159537
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3f20f0cf0f03f40f10fc403c00c00f00cf03fd
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 7811159557
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c0fd0ff433c00c003c03c43f2
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 7811159577
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0fc83c33c3c0fd0ff433c00c003c03c40f2
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 7811159597
noncomputable def c516tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0cc3c00cf0c33ccfcc0c03c000c00f300fcc00c3c
noncomputable def c516tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1303c40cf1333c4cf31300c4cc3130cc400f1
noncomputable def c516tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c516tlll c516tllr
noncomputable def c516tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f40f3d33cf4c0fd330f4033d000f4c03d030f4c33d
noncomputable def c516tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2cc3c83cf2cf3c8cffd00ff4c3fd03ff430f2
noncomputable def c516tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c516tlrl c516tlrr
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c516tll c516tlr
noncomputable def c516trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f3c030cc0f33030c00f3003ccfc83ff2cffc83c03
noncomputable def c516trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3cf30c33c3ccf0c0cc30030c30c3cc30c3cc3
noncomputable def c516trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c516trll c516trlr
noncomputable def c516trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf0fc3f3f0f0c33c330fcff0f300fcf03f330f
noncomputable def c516trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf03f3ccfcf0ff3c33cfcf33c03cf30f3f33cf
noncomputable def c516trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15567) c516trrl c516trrr
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c516t⟩
theorem c516tlll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlll.values = true := by
  decide +kernel
theorem c516tllr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllr.values = true := by
  decide +kernel
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c516tlll c516tllr (by decide +kernel) c516tlll_closed c516tllr_closed
theorem c516tlrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrl.values = true := by
  decide +kernel
theorem c516tlrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrr.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c516tlrl c516tlrr (by decide +kernel) c516tlrl_closed c516tlrr_closed
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trll.values = true := by
  decide +kernel
theorem c516trlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlr.values = true := by
  decide +kernel
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c516trll c516trlr (by decide +kernel) c516trll_closed c516trlr_closed
theorem c516trrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrl.values = true := by
  decide +kernel
theorem c516trrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrr.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15567) c516trrl c516trrr (by decide +kernel) c516trrl_closed c516trrr_closed
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 9110359217
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73313cc40f13cc303100c0330ccc0331
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0fd0ff73fd0cf733dcfc403dc0f40fd
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c3cecf38c033fc80ce33c83f2cfcb0ce
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3cc0f0f0f3c33f0cf0f
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 9142359217
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73313cc40f13fc303100c03f0cfc0331
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0f433dcfc4ff100f733d
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fecfc8ff2c3c8cf20fc80fe
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3f0cc0f330c3c3cf0cf0f
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 10374359217
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c00e0c38c0f0ff43f103f43f000c00f003c43f2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 10390359217
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c3f200380fd00c00f10ff430e
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 10422359217
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c33e0f0cf0f0fc80fd0ff40f100c00f00fc403e
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 14211159337
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c40fdf330f0cfc33fcc3033ff00033f3000c3c30f3c3c0c
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30fc3f20f0cffdf3f43fdfff7c3f
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 14211159477
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc03f203f0c30ff003c403fd000c0f03cfc0f3f032
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14211159537
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3ff0fccff0ff43f203f4cfdf3f43c3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 16806359217
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ff0c3fcf0ff03f0cf03efc0fbf03ffc0cbf0fd00ff400f1000c3f0303c3f403f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 20611159237
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc83c330fc0f103f40cc00c000c0f303fd
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 20611159257
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f100f43cc00c03f00333031
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c333c83f2300cc3f
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 20611159297
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc40cc00c00f00fc03cc
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0fc83c300fc0ff
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 20611159337
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0fc83c33cfc0f103f40cc00c03300f303fd
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 20611159357
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3f20f0cf3f0ff40f103f43cc00c00cc0cc40f2
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 20611159377
noncomputable def c531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf133f30c03130f30cccc00f300fcccffc00ff00ffc033f0000c003f0ccfc0c0cc
noncomputable def c531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f32cccc80f3233ff4c3fd03ff43332333f4cf3d303f4c33d300f4033d03cf403fd
noncomputable def c531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c531tll c531tlr
noncomputable def c531trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc303f0c3fc30cf0c3cc3cf30f33c3cc30f30030c30c03f20c3cb30f203fc80cc3
noncomputable def c531trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc03ff30fff33ff0f3fc0cff333fc30ffcccff3f3fcc3ff3cff
noncomputable def c531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c531trl c531trr
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c531t⟩
theorem c531tll_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tll.values = true := by
  decide +kernel
theorem c531tlr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tlr.values = true := by
  decide +kernel
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c531tll c531tlr (by decide +kernel) c531tll_closed c531tlr_closed
theorem c531trl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trl.values = true := by
  decide +kernel
theorem c531trr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trr.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c531trl c531trr (by decide +kernel) c531trl_closed c531trr_closed
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 20611159397
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30fc830330fc3f103f43cc00c00cc03c43fd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 20611159437
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3ff0fccff0ff43f203f4cfdf3f43c3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 20611159457
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f40fd0fc703103c4c3d3ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcfff00fcf20fcbffd0ff4ffd33c83c3
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 20611159497
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 20611159537
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff43f230fc0f10fc40fc00c03f00ff00fd
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 20611159557
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc83c330fc3f103f43fc00c00fc03c43fd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 20611159577
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 20611159597
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 21891159217
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0cc3f33fc3fd00c00f103f43f2
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 23190359217
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0f383c33cfc3fd0fc80f100c033003f40ce
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 23222359217
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0fd0ff40f100c03f00fc43f2
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 198279257
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc303f0c000e00f380003000340032000c000cc003c403f2
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 198343257
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c00ce003c803f200f383031003c400cc000c0000c000c4003d
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 2758247297
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03c303f0c00030033803ce0030c03f2000c800f2000c400300003000cc003c4000e
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 15558247297
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c003f0000c00ce00f3800c300fc800f1000c800cc000c0000c0c0c4000e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 198263437
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310c0f000fcc03f0003c000c030303c0c3003c
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cb00cd0c334c00d003c700f10003400cd
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cec0338c0ce00f38c3f2303c803f2c0fc800ce
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0f0fc333f0c33c300f0f03c330f0c0fc3
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 198295437
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf033c3cf0c3cffc003cf0f3cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f3bfcd0f34fcd0fc8ccd03c40cd3ff0cfcf3f03fcfff3ccd
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 198303437
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3f3cf0f033c3cf00fc
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430d3c37f0d0034c0d00c433103c7c0d
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc80ce0f3bfcdf3343cd3f340f2
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 198311437
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd51c000e6c1ce880035cc745c000e6c291700039b0451c000e6c2915800058c452200016329158000180000000006022b580001807456000163008a0003894
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd522000d8b5ce88073bb97456000d8b6915800362d4522000d8b754700738dc06a801ce3728e700738dcd522000d731ce700738dc451c01ce3700000003281
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811190326732) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22801b1d181aa006c746a3a201b1cb9148806c72ed52201b1cb800000653820010019687808a0073bb9452201ceee75488073bb906a801ceee5ce8806c72e
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ef9d2300013be75ac00d0e77cd2003439de9980000ca7403022839ddd181aa0e77746a39c39ddd191470e77746d51c39ddd180040e77cd2
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986169108294) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811190787001) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7700e601940018000), (unpackWindows 15 3 5 0x681aa0114d5228a468e8b9d1d51c8a3a8e739cea456e8ac0040000), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811190326732) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986169108294) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811190787001) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 198351437
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400fc303f0303c000c3c0303c0c3303c
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c33ceccf38f00e0c3f730fd00fc803ce
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 198375437
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f203383ce03f4cfdfff00f10fc7cfd
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 198383437
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0f0fffd0fc80cef3f43fd0fc40fd33f4ffd
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 198391437
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c3f403f200f3800fc000c0f0300c0f000f1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 198255457
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c03403f200f3800f1000c0c030003f030f1
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 198279457
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcb003200fcb03f2003c700f1000c000fcc03f0300d
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc303f0f0fc333f0cc00300f3b03ce30f38c0c3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 198247477
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc300fc8300e00f3800f1000c0c030003f030f1
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 7878247497
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f00f3cc3cf0033c030f30c3cc0cf0003cc0fc30ff0c3cc00030c00c00f3033cc3003c
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320f3c4cff1c33c4c0f1033c4ccf1003c40ffcc3ff003fc033f30cfcc0ff300f1
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00f0fce33f38c3ce00f3b03ce03f38c0ce30038cf0e33fcb03f230fc833f20ffc8ccce
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf03f3f0fcf0f33c3f0f0c33c33cf0ff0f0fc333f0c33c30c30c3cc303f0c300f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 20678247497
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x303f00f380fc3003c40030003f003f2
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 201455297
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c00c300f0c03ce0003800ce0000c00f2003340032003c400300003000310003403f2
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 201455457
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03f20033803ce003c4000d000c0003c0c0c400cd
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 201455497
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0334c032303cb00f1c00370031000c0003c003c400cd
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c3fc30cf0c0fc3c3f0cc3ce0c00c03ce30038c0cec0f3830c3
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1481479217
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf00f380fc3003340030003c403f2
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 14281479217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ce03f0c00cd000c03030003c403f2
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 201535237
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3003f403f200f3800f1000c0c0300c03030f1
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 201535277
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c803f2003f700fd300c800f1c03c4300c000c03030c00c7003d
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c3fc30cf0c0fc3c3f0f03ce30f38c0ce30fc8c00e00f3830c3
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 201535297
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f200fcb03f2003cb00fdc00cb00f2000f400f1c03c4300c000c03030000c400fd
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c3fc303f0f03c330f0f0fc33030cc3ce3000c03ce0033b00cec0f3803c3
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 201535497
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fcbc032003f700fdf03c800f1c03c4303c000c03030c00c7003d
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f0cffc33cf0c0fc3c3f0fc3ce3c00c03cef003bc0cec0f38f0c3
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 7881551217
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ccc40f1c3c4f3000c0330ccc3031
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3f43fdcff733d00f703d0cf40fd
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3c380cec338ff233c83f2cfc8c0e
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c3cf38fce0f0cfc3
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 20681551217
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ff000c03f0cfc3031
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83fdcff40fd3fc403dc0f70fd
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b0ce3338c0e0fcb3f23fc80ce
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc33f383c3cf0c0ff
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1481559217
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f00fc803ce03f0c30f1000c0c030003c400fd
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 14281559217
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f03f0c03f200f38303f3c3f400fd0c3f7f030000c0f030003c7f0fd
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1487847257
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf00f3803c303f0c00f200fc80031000c0000c003c400ce
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1487847457
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c03ce03f0c000f003c403f2000c0003c0c0c400ce
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 2767855217
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcf00f380fc3000340030003c403f2
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 14287847237
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00fc803ce03f0c00f1000c0c0300c03030f1
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
