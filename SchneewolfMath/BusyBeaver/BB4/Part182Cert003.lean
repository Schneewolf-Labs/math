import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c444M : Machine 4 := unpackMachine4 9023093337
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c000c0cc4c0d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 9023093437
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff03ff0f30f80cd33c8f3e03c403c0cc433000c0c303cc0c0d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 9023093537
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c0d3c34cf20cc40f100c00f000f03f1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3fc0f3cf8cfe3ffbf0f
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 9023093557
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c003c0cc4c0d
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 9023093577
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03c0cf33c8c3e303c00d303433100c003c03c40f2
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 9087101217
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc400f1f0fc3cff0000c7cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c83c0d0cc343f0d00034300d3f3c4f3f13ffc40c0d
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff8f003fc3fbfcfefcffbfc3efccfbf03e0f3c8303e0f0fbff3e
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c00cf3c33cfccf3f03cf30f3cc0cff033c03cff0f
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 9727101217
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc343c0d0cc34300d00cc400f1000340c0d
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3e0c3c83cf20c0f830323f334f3cd3ff343c32
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf30f3fc3cf00f3f0ccf3333fcccfc0f
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 9407109217
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f033c0c330f8f3ef03cc0d33c833100c033003c403e
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 10047109217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8f0d33c8ff203c43f100c03f00cc4c0d
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cf03cfc0f3cf8cfe3ffbf0f
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 9087117217
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc400f1f0fc3cff0000c7cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c83f0d0c0c83c320c0343c0d3f3c4f3f13ffc4330d
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f00cf303fcffbfffe3c00fff3efc3fbfc3efc0f83c3efccfbfcfe
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c00cf3c33cfccf3f03cf30f0003cf00f0303cff0f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65283) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65283) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 9727117217
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f00c3c3f0f00f3c3fc30fccc3f030000c030300f0c3ff30
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3f3340c0d0f03400cd00cc400f10ffc3fff0000c4300d
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0ccfc330c0f83c3e000cc3c320c3c8ffcd3cf340fcd0c0c83cf2
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0f0033c330f3cc3c3f0f0003cf00f3cccc0f333fcccfc0f
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 9023133237
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccc033c0c3330cf000c3030f0c3cf0
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f40f1ccc4f31fcc70f1
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdccf4f3dfcf7cfd
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc0ff3c8c3ef0f80cf
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 9023133337
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f033ccf230f4cfd30fbc0c0cc400c00c3c3030300f1
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 9023133357
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033ccfd33c8c3e0cc40f100c3c30f030c3d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 9023133377
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033ccfd33c8c3e0cc40f100c3c30f030c3d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 9023133437
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f033ccf233f7cfd30f80f130f7c3c00c3c300cc7c3d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 9023133537
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1fff03fc3ff033133f3ff0f0f3cf000c3c300fc3cfc
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfff3c0cf3ffbc0ff33cff230f8ffd3cf4cfd33c8cfe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 9023133557
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033ccfd33c8c3e0cc40f100c3c30f0f0c3d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 9023133577
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf7ffc0cc40f1ffc3c3c00c3c30f3c3cfc
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3fc0f033fccf30f8cfe3ff4cf23fc8ffe
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 9023133597
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c3dfff3cfc3ff0331f0f0ff0ffc0cf000c3c30f3c0cfc
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cf30f8cf23fc83fd3cf4cfd3ff7c0f
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 9087141217
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7cf130f7c3d0cc40f100c3030f0c4cf1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f033cccf30fbc3efcf7c3233cbc03
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 9727141217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cfc0f33cbcfdf0c8c3ef0f40f130f7c3100c3c300cc4cfd
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 9087149217
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d03c4cf100c30300cc7cf1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f033cccf30fbc3ef0c8cf2f3cbc03
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 9727149217
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d03c4c3d00c3c300cc7c3d
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f033cccf30fbc3ef0c8cf2f3cbc33
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 9727157217
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f033cc3ef3f4cf2f0ccc3df0f433100c3c3003c4cfd
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 9023173237
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf230fbc0f0cc40f100c000c0330c3d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 9023173257
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33c803d30f433d0cc40f100c00f003303f1
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cf3ffbc0f30f8f3e33fbf0f
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 9023173337
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf30f8f3ef03c0f130f40cc00c03300cc4cf2
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 9023173357
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c00cc0cc4c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 9023173437
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03ccfd03c4c3df0f7cfd
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 9023173457
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c00fc0cc4c3d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 9023173477
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c00fc0cc4c3d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 9023173497
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc803d30f4f3d0cc40f100c00f003f03f1
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccf303fc0f3cf8cfe3ff8f0f
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 9023173537
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c3d3cf4cf20cc40f100c03f003f03f1
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3fc0f3cf8cfe3ffbf0f
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 9023173557
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230f4f3d33c80f100c00fc0cc43f1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3fc0f3cf8cfe3ffbf0f
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 9023173577
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20cf4f3d33c80f10fc40fc00c00f00cc4c3d
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff03ff0f3cf8cfe3ff80cf
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 9023181217
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23cf40fd33c83f100c033103c4c3d
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3fc0f3cf8cfe3ffbf0f
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 9407189217
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8f3d33c80f100c03300cc4c3d
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f3cf80fe0f0ff0f
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 10047189217
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8f3d33c8ff203c43f100c03f00cc4c3d
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cf0fcfc0f03f8cfe3ffbf0f
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 9023197217
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3ef03cc3d00c033103c4cf2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 9023429437
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f003fc3ccf0ff3c0c3f3f3f0fffc3f0f0000c3f030ff3c0f03c
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c303e0ccf83f3e3ff3430f2003c4f0cd3cf343cf2
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 9023533497
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf230f8c0f03c400d00c00fc0cc43cd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 9727685237
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2003c700f130cc40331c0cc7c3313cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cffffcc00cfcffcfcff30ffccfff3c3fcfc3fe03fcf03fe0c0f803fe30ff8cff3
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 9727685297
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc80f1f0c8cf230c433100c0ccc3f30f31
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ff83f330f8cfe0ffb00f
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 10301125217
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc3e033c03003c4302
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 10365285257
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230080f100c000c00c70f1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf030f0c3033c03e3c080c2c308c3e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 10365285457
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b002f00830203c70f100c003c30c4002
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf030f0c3033c03efc080c2c308c3e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 10429293217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e030c30200c00f100340c2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 10749333217
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0c3330f33e30f833e3cf803e0308cc20c340300cc40f10c0b03e
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 10749413217
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c3e3f08cc20f0803e0c083f10cf433100c00f003c40c2
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0c0c3330cfc3cff8cfe0ff80feccf8f3ec3f8ffe
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 11005285257
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230080f100c0c0cc0c70f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033c03e3c080c2c308c3e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 11005285457
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b002f00830203c70f100c0c3cf0c4002
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033c03efc080c2c308c3e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 11069293217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0800c20cc343ff10c0343f0d0c3c4cff0003c4c0f0000c0c03030fc033f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c00cf003cc0cf30c33cf0fe3cff8033e0c0f8f03e03cf8fffe
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 10365445257
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc30c0cfc00cf0230f80c30c0b0f1300803100c000c03c7302
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 10365445457
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f0c3033f003fc08c3e030f302f00830203c403000f0c31c3c4f02
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 10429453217
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80c3003403003c4302
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 10429493217
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80c3003403003c4302
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 10429573217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033cffe30f8cfe030c3fd00f40fd03c403003c03f00fc4302
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 11005445237
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f13f303cccf330ccfc300cc33300f1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffe33f8f3efcfbcfe0cf8c3ef0f8f020c0b302fc0b33e
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f3033fcf3c3cccf30fcf0cf
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 11005445337
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e03cc0f100c000c3030302
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 11005445377
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e03cc30200c0c0c03c403e
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 11005445537
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033cffe0c08c3e33f80f3
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 11005445577
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0cf03f83fe03cc0f10c08cfc00c0c3c3ff0c3e
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 11005445597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80f303c403030f0302
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 11069453217
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0d00c08300d0cfc43ff10cc34cff0003c4c0f0000c0c03030fc030f1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf033cc00cf0c33cf3fe3fff80f3e3c0f8033e3c3f800f3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 10365957217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c43f100343f000c033003c0031
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c303033ccfe3c08c3e3cf8ffe
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 11005957217
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03343cd33c003100c0c303cc00f1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc00f0c3cf3e0c08f0230f8033
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 10302013257
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f7c3100c703130c7331
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcfd0ff73fd03f70fdf0f433dccf4cfd
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30f8f3e033ff020c0b3023c08cc2
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 10302013457
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd3c3c4fcf1030f40c31000c033300ccf000f1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf0033cf0cf0333c333e0cc08303efc0fbf33e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 10302013477
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf40cfd030c400f1030f4333c3c3f0f0f0000c033303f3c0fcfc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccffccf800cf3c33c303efc0f8f0c200c0833023f308333e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 10302021217
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc080c3d0ccf40302003c4f0f1000c00c310ccc4fcf1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf0033cf0cf0333c333e3f308303efc0fbf33e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 11006037217
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d33f4ffdf3c003100c3c30fcc00f1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f033cc333c08c3e3cf8f33
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 11006341217
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc08333d033f4f0f1000c03330003c4fcf1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf0333c0c33fc0f8333efccf800cf
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 11070253217
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf308302fc08f0d3fc4c0df0080f130c4f31c3c0030c0c3330cfc0cf1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccf303c03303ccf0ff3f8f3efcfbc3e00f8c3e0cfbffe
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 10302573257
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3433230f80f100c0cf0033000d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 10302573477
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33230f80f100c0cf003f03cd
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 10302581217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df3c003100c3c3033c00f1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf3230f80cf30c83320f373cd3f37332
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 10430589217
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c3c330f833200f80fe0f3400d0334cf000c0c3003c4032
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 11070589217
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4c0df037cf000c0c3033c00f1
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbfcdc0cb3cd3337ccd0f34fcd
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0fec3fb03e3ccbf3200f8c3e
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fff3033f3f333cfcf30fccff3
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 10302621237
noncomputable def c523tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f330ff0c00330c0cc00c30c30c0f030000c30030fc0c0fc30
noncomputable def c523tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c03cf03c3c3f0f0033c300f00c3c3ff30c3cc0ff30003c330f0
noncomputable def c523tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c523tllll c523tlllr
noncomputable def c523tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc33ff0fcfc00ff0c3fc033f0ccfc003f03f3c3fcf0c0fc0f3f0
noncomputable def c523tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30c03c33cc0c00c33030cf00300c0cfffc0000cc00330c0c
noncomputable def c523tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c523tllrl c523tllrr
noncomputable def c523tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c523tlll c523tllr
noncomputable def c523tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff33003ccc3333cccc3f330f0ccfc33300ccf3c3000ccf03300ccc
noncomputable def c523tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c4f031fff300031c00c70fccf3f33f3ccf0f30f3cc03f30ffcc
noncomputable def c523tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c523tlrll c523tlrlr
noncomputable def c523tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1f3cc4ff31ffcc7fc3103cc7cc31030c70c313f0c70f31
noncomputable def c523tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xdc00340ff1c3fc7cff100fc703f1033c70cf1f33c7c3f1
noncomputable def c523tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c523tlrrl c523tlrrr
noncomputable def c523tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c523tlrl c523tlrr
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c523tll c523tlr
noncomputable def c523trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff034030d0f0373c0d3f0340c0dc3034f00d0c037300dfc037cc0d
noncomputable def c523trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc37ff0df3c343f0dcfc37f30d03c37330df0c34330d3cc370f0d
noncomputable def c523trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c523trlll c523trllr
noncomputable def c523trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3733cd00f3703cdf0f373ccd3f337f0cdcc334f0cd0f337fccd
noncomputable def c523trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33032fc0c8ffcdfff343032f3f343fcdfcf340fcdc3f373fcd
noncomputable def c523trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c523trlrl c523trlrr
noncomputable def c523trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c523trll c523trlr
noncomputable def c523trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccbcf323cccbf33203ccbc3320ccc80332cf0cbfc32c0ccb3332
noncomputable def c523trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f83c3ecffcbfff20c0fb33f2fcfcbff32cfcc8ff320cfc83ff2
noncomputable def c523trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c523trrll c523trrlr
noncomputable def c523trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffb3ffecf3f833feccff830fecc3f83f3e0ccfb333ecfcf83cfe
noncomputable def c523trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcff3f3f03cff0f3c0fcfc333fcccfc033fc0cf0333c03cf
noncomputable def c523trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c523trrrl c523trrrr
noncomputable def c523trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212030) c523trrl c523trrr
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fcc00), c523t⟩
theorem c523tllll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tllll.values = true := by
  decide +kernel
theorem c523tlllr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlllr.values = true := by
  decide +kernel
theorem c523tlll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c523tllll c523tlllr (by decide +kernel) c523tllll_closed c523tlllr_closed
theorem c523tllrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tllrl.values = true := by
  decide +kernel
theorem c523tllrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tllrr.values = true := by
  decide +kernel
theorem c523tllr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c523tllrl c523tllrr (by decide +kernel) c523tllrl_closed c523tllrr_closed
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c523tlll c523tllr (by decide +kernel) c523tlll_closed c523tllr_closed
theorem c523tlrll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrll.values = true := by
  decide +kernel
theorem c523tlrlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrlr.values = true := by
  decide +kernel
theorem c523tlrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c523tlrll c523tlrlr (by decide +kernel) c523tlrll_closed c523tlrlr_closed
theorem c523tlrrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrrl.values = true := by
  decide +kernel
theorem c523tlrrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrrr.values = true := by
  decide +kernel
theorem c523tlrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c523tlrrl c523tlrrr (by decide +kernel) c523tlrrl_closed c523tlrrr_closed
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c523tlrl c523tlrr (by decide +kernel) c523tlrl_closed c523tlrr_closed
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trlll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trlll.values = true := by
  decide +kernel
theorem c523trllr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trllr.values = true := by
  decide +kernel
theorem c523trll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c523trlll c523trllr (by decide +kernel) c523trlll_closed c523trllr_closed
theorem c523trlrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trlrl.values = true := by
  decide +kernel
theorem c523trlrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trlrr.values = true := by
  decide +kernel
theorem c523trlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c523trlrl c523trlrr (by decide +kernel) c523trlrl_closed c523trlrr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c523trll c523trlr (by decide +kernel) c523trll_closed c523trlr_closed
theorem c523trrll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrll.values = true := by
  decide +kernel
theorem c523trrlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrlr.values = true := by
  decide +kernel
theorem c523trrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c523trrll c523trrlr (by decide +kernel) c523trrll_closed c523trrlr_closed
theorem c523trrrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrrl.values = true := by
  decide +kernel
theorem c523trrrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrrr.values = true := by
  decide +kernel
theorem c523trrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c523trrrl c523trrrr (by decide +kernel) c523trrrl_closed c523trrrr_closed
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212030) c523trrl c523trrr (by decide +kernel) c523trrl_closed c523trrr_closed
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 10302621257
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c7cccf033f0cff33cf03fc3f3000c3c3033c3ff0
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d0c3700dcfc400d3037f3103c7331f0c43313cc70f1
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c323f37fcdf0cbccd0f370cd3c37f0d33373cd
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf33f8ffec33fff230fbcf2fcc8cf23fc8f3e
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 10302621297
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf00f3c0fcf03c3c3ff300c3c3f0f0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0d00c34330d003c40c3103cc40c0d3ff30fccc3cf33fff0fcfc0fff03c3300031
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33323f0c803323c0c8ffcd0c0c83c323cf3403cd0cf343ccd0c334f0cd3f3343fcd
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcff333fc3cf0033fc30ff3c3fc0cff003c303e0f0f833f20fcc8ff320ffcbcc0f
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 10302621337
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3000c00c0cf03fc0c0c
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fc8c3e3cf83320cc40f10f34cf2
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 10302621377
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8cf20f343323fc8331f333fccf03003033c0ff0fc300f1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 10302621457
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0f0fc0f3c0fcf03cfc0ff300c3c0fc30000c0f0303ccc0f0f0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf034fc0d0c034f00dfc0340f31003c400313cff0fffc030c4000d
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cdfc3343ccdff334ff0dffc37f30d00c34f30d03c3430cd
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f800cf0cfc83ff20c0f803320ccc830320ff37ffcd0f0c83f32
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 10302621477
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203cc400f100f34f0fc000c030f00f3c0fcfc
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf0333ff33e0c0fbf03e0ccf800cf
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 10302621537
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0cc7cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfe3ff80cf33c8ff20fc43cd0cc8c3e
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 10302621577
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7c3c00c0cf03fc3cfc
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cc3e0cc8cf23fc8cfe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 10430637217
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cffe30f8cfe0c0c3f10f34ff000c0cf003c4332
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 10750637217
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40cd3fc3ff000c7f3033c3c3000c0c303cc3cf0
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033cc3e3cf830330c83320f34fcd00c8f32
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 11070637217
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd00c8f0d3fc4c0d0334ff003c4f3000c0c3033c0cf1
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c00f0ccc0f3033ff3ef3f833e30fbc3e3cfbffe
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 10302653237
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3300f1c3c700c00c0cf0f3c0ccc
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffcc8c3e033f3323ff7ffd0cc8f32
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 10302653257
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f40fd03c7cccc0c70f1f033cf03033c3000c0c3033c0ccc
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cffccb3323cc8c3e30c8ffdfff43fd33f7cfdcff4332
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 10302653457
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0cc8c3e0ff4cfdf3f7c3203c4cfcf0c4cf000c3c30f0f3c3d
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 10302653497
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8c3ef03c0f100c0cf033f03fd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 10302661217
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e033fc32f3f43fd0cc80f1f0f4cf000c3c30f0c4cfd
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 10430677217
noncomputable def c540tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4c031003c4c03d3c3c03cf0000c0f0300c3c0fcf0
noncomputable def c540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33332cc0c803320ccc833fd0c3f730fd00ff733fd
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c540tll c540tlr
noncomputable def c540trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c30f30c30330f333ecc0f8033e0ccfb3003
noncomputable def c540trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf0333ccccf0f33c30cf3c03c00cf3033cf0cf
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c540t⟩
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  decide +kernel
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  decide +kernel
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  decide +kernel
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 11070677217
noncomputable def c541tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33d003c7f03d0ccf43cf0000c3f0300c3c3f031
noncomputable def c541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8f03efc0f80332fc3f403fdfc0c8303e
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c541tll c541tlr
noncomputable def c541trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cc0cf33f3ccf0f33ccfbf33efc0cff0f3
noncomputable def c541trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33c3ccf3f33ff0cf0033c30cf3c33c0ccf
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c541t⟩
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tll.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlr.values = true := by
  decide +kernel
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trl.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trr.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 10302709237
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd00ff703fd003c4f3ccfcf3300f10cf30c0ccf033330f0000c030f0c003333cc
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cf0c0f800cf3ffc83ff2cffcbfff233fc80ff2c3fc8c33200ccb0332f0ccbcff2
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 10302709457
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f1f0f4cfc00c0cf03fc0ffc
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cc3efff43320fc8cfe
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 10302709497
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c0cff33fc0f30f8f3efc3c33203c43fd33f003033c0ff03ff03f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 10366725237
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8c3e33c43f13fc400c0c300f000c03300fc00f1
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf030c0cf333fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10366725257
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0c33cf03e00cf80cc30c3c40332000c0030c003c4303e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 10366725297
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c30cf0030c033e0000c0cc30c0f830f100cc8030c000c0000c003c4f03e
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 10366725337
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f8cf10cc830c00c000c03c7c3e
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 10366725357
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f03e3f3c403320ccc830f13c3c40c31000c0030c003c43cf1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf3f33c30cf3c33c0ccffccf80cc300cf8333e3ccf800cf
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 10366725397
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0c3033ff3e0cf8f3e000cc3e33c43320c300300cc000c03c7c3e
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 10366725457
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0c33cf03e00cf80cc30c3c40332000c0033c003c4303e
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 10366725497
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fccff303c0cf333cc3c33f000c3030ccc003c
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb3323ccbf323fc7ff1c3c4cf1f3c4332
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30fffe300cf033cfbf3ef0f833eccfbcfe
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3c3c0cff30cfc3303f0cf
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 10366725537
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83f13fc43320cf00f100c00f000f0cf1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c3033cccff3f8ffe3cfbf3e33fbffe
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 10366725557
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f8cf10cc833c00c003c03c7c3e
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 10366725597
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f8cf10cc833c00c003c03c7c3e
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 10430733217
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8c3e3fc400d0c340f133c40f000c03300fc03f1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf030c0cf333fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 10430773217
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcf833e3cf80c330f830d0cc8cf100c00f10037c3e
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 10430853217
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f803d0cf433233c43f100c00f003c4ff1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c3033cccff3f8ffe3cfbf3e33fbffe
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 10494725217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3e0cf8f3e030c03e30f8cf100c00f10ccbc3e
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
